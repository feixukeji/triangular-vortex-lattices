import ExactCertificates.TaylorPrimitive

/-!
# Exact radial differential equations for nonperiodic Fourier columns

The endpoint at zero is the periodic value or derivative at the pole
times a real scalar. Both vanish for every allowed pole, including
the origin. The upper endpoint is the transformed background in the
simple-pole case and zero in the double-pole case.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Spectrum Pole Quadrature Vortex.Repulsive
open scoped Real
namespace Compact.Radial
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800

def upper (j : Order) (n : ℤ) (t : ℝ) :=
  ∑ m, primitive j (periodicExpansion.a m) (periodicExpansion.u m) n t
    (periodicExpansion.u m)

def lower (j : Order) (n : ℤ) (t : ℝ) :=
  ∑ m, primitive j (periodicExpansion.a m) (periodicExpansion.u m) n t 0

def origin (t : ℝ) :=
  (beta*h)⁻¹ * Real.exp (π*(h - (beta*h)⁻¹ / beta) * t)

private theorem origin_eq (t : ℝ) :
    (origin t:ℂ) = invWidth 0 * Complex.exp (rate (invWidth 0)*t) := by
  simp only [origin,invWidth,Quadrature.width,Complex.ofReal_zero,zero_mul,sub_zero,rate]
  push_cast
  rfl

theorem upper_simple (n : ℤ) (t : ℝ) : (upper .simple n t).re = backgroundDual t := by
  have h := background_expansion true 0 t
  rw [iteratedDeriv_zero,ite_eq_left rfl] at h
  rw [h]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [primitive,mult,plain,phase,Bounds.waveAt,waveWidth,waveAmplitude,invWidth,mul_assoc]

theorem upper_double (n : ℤ) (t : ℝ) : (upper .double n t).re = 0 := by
  simp [upper,primitive,mult]

theorem lower_re (j : Order) {n : ℤ} (hn : n % 36 ∈ residues) (t : ℝ) :
    (lower j n t).re = 0 := by
  cases j
  · have he : lower .simple n t = (∑ m, periodicExpansion.a m *
        phase (periodicExpansion.u m) n) * (origin t:ℂ) := by
      rw [lower,Finset.sum_mul,origin_eq]
      exact Finset.sum_congr rfl fun m _ => by simp [primitive,plain,mult,mul_assoc]
    rw [he,Complex.re_mul_ofReal]
    change periodicExpansion.value n * origin t = 0
    rw [periodicExpansion_value,(periodicProduct_jets hn).1,zero_mul]
  · have he : lower .double n t = (∑ m, periodicExpansion.a m *
        ((π:ℂ)*Complex.I*periodicExpansion.u m*phase (periodicExpansion.u m) n)) *
        (origin t:ℂ) := by
      rw [lower,Finset.sum_mul,origin_eq]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [primitive,plain,mult,sub_zero]
      ring
    rw [he,Complex.re_mul_ofReal,← Expansion.value_deriv,periodicExpansion_value,
      (periodicProduct_jets hn).2.1,zero_mul]

theorem sum_equation (j : Order) (n : ℤ) (t : ℝ) :
    upper j n t - lower j n t =
      -((factor₀ n t:ℂ) * (bandWaves true j n).moment 0 t +
        (factor₁ t:ℂ) * (bandWaves true j n).moment 1 t +
        (factor₂ t:ℂ) * (bandWaves true j n).moment 2 t +
        (predecessor j:ℂ) * (bandWaves true .simple n).moment 0 t) := by
  simp only [upper,lower,← Finset.sum_sub_distrib,primitive_integral,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,band_integral]

def source (j : Order) (n : ℤ) : ℝ → ℝ :=
  match j with
  | .simple => backgroundDual
  | .double => poleDual .simple n

theorem dual_jet (j : Order) (n : ℤ) (k : ℕ) (t : ℝ) :
    ((bandWaves true j n).moment k t).re = iteratedDeriv k (poleDual j n) t := by
  rw [poleDual,Waves.iterated]
  rfl

theorem equation (j : Order) {n : ℤ} (hn : n % 36 ∈ residues) (t : ℝ) :
    factor₀ n t * iteratedDeriv 0 (poleDual j n) t +
      factor₁ t * iteratedDeriv 1 (poleDual j n) t +
      factor₂ t * iteratedDeriv 2 (poleDual j n) t +
      source j n t = 0 := by
  have he := congrArg Complex.re (sum_equation j n t)
  simp only [Complex.sub_re,Complex.neg_re,Complex.add_re,Complex.re_ofReal_mul,
    lower_re j hn,dual_jet,sub_zero] at he
  cases j
  · rw [upper_simple,predecessor,zero_mul] at he
    rw [source]
    linarith
  · simp only [upper_double,predecessor,one_mul,iteratedDeriv_zero] at he
    rw [source,iteratedDeriv_zero]
    linarith

end Compact.Radial
end
end TriangularVortexLattices.ExactCertificates
