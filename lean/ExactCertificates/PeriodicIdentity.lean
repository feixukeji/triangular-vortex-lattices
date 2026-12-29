import ExactCertificates.PeriodicExpansion

/-!
# The cleared periodic identities

Evaluate the finite sums as sine quotients, retaining equality even at
the zeros of the denominator. The subtracted value and slope are the
actual jets of the periodic product.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open scoped Real
namespace Pole

private theorem shifted_diff (n t : ℝ) :
    (∑ k, shifted k n * (z (t-n)^k.val - 1)) =
      periodicExpansion.cvalue t - periodicExpansion.cvalue n := by
  rw [Expansion.cvalue, Expansion.cvalue, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : z (t-n)^k.val = phase (periodicExpansion.u k) (t-n) := (phase_nat _ _).symm
  rw [shifted, he, mul_sub, mul_one, mul_assoc, phase_add]

private theorem shifted_slope (n : ℝ) :
    periodicExpansion.cslope n =
      2 * (κ:ℂ) * Complex.I * ∑ k, shifted k n * k.val := by
  rw [Expansion.cslope, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : periodicExpansion.u k = k.val / 18 := rfl
  rw [shifted, he, κ]
  push_cast
  ring

private theorem simple_clear (n t : ℝ) :
    (simpleExpansion n).cvalue t * (z (t-n)-1) =
      κ * Complex.I * (z (t-n)+1) * (periodicExpansion.cvalue t - periodicExpansion.cvalue n) := by
  rw [simple_cvalue, Finset.sum_mul, ← shifted_diff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, simplePoly_clear]
  ring

private theorem double_clear (n t : ℝ) :
    (doubleExpansion n).cvalue t * (z (t-n)-1)^2 =
      -4 * (κ:ℂ)^2 * z (t-n) * (periodicExpansion.cvalue t - periodicExpansion.cvalue n) +
        2 * (κ:ℂ)^2 * (z (t-n)^2 - 1) * ∑ k, shifted k n * k.val := by
  rw [double_cvalue, Finset.sum_mul, ← shifted_diff, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, doublePoly_clear]
  ring

private def halfPhase (u : ℝ) := Complex.exp (((κ*u:ℝ):ℂ) * Complex.I)

private theorem half_square (u : ℝ) : halfPhase u ^ 2 = z u := by
  rw [halfPhase, sq, ← Complex.exp_add, z, phase, κ]
  congr 1
  push_cast
  ring

private theorem half_sincos (u : ℝ) :
    z u - 1 = 2 * Complex.I * halfPhase u * Real.sin (κ*u) ∧
    z u + 1 = 2 * halfPhase u * Real.cos (κ*u) := by
  rw [← half_square, halfPhase, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  have h : ((Real.sin (κ*u):ℂ))^2 + ((Real.cos (κ*u):ℂ))^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (κ*u)
  constructor
  · linear_combination h - ((Real.sin (κ*u):ℂ))^2 * Complex.I_mul_I
  · linear_combination -h + ((Real.sin (κ*u):ℂ))^2 * Complex.I_mul_I

private theorem simple_complex (n t : ℝ) :
    (simpleExpansion n).cvalue t * Real.sin (κ*(t-n)) =
      (periodicExpansion.cvalue t - periodicExpansion.cvalue n) *
        (κ * Real.cos (κ*(t-n)):ℝ) := by
  have h := simple_clear n t
  obtain ⟨hs,hc⟩ := half_sincos (t-n)
  rw [hs, hc] at h
  apply mul_left_cancel₀ (show 2 * Complex.I * halfPhase (t-n) ≠ 0 from
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.exp_ne_zero _))
  rw [Complex.ofReal_mul]
  linear_combination h

private theorem double_complex (n t : ℝ) :
    (doubleExpansion n).cvalue t * (Real.sin (κ*(t-n))^2:ℝ) =
      (periodicExpansion.cvalue t - periodicExpansion.cvalue n) * (κ^2:ℝ) -
        periodicExpansion.cslope n * (κ*Real.sin (κ*(t-n))*Real.cos (κ*(t-n)):ℝ) := by
  have h := double_clear n t
  obtain ⟨hs,hc⟩ := half_sincos (t-n)
  rw [show z (t-n)^2-1 = (z (t-n)-1)*(z (t-n)+1) by ring, hs, hc, ← half_square] at h
  rw [shifted_slope, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_mul]
  apply mul_left_cancel₀ (show -4 * (halfPhase (t-n))^2 ≠ 0 from
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.exp_ne_zero _)))
  linear_combination h - 4*(doubleExpansion n).cvalue t*(halfPhase (t-n))^2 *
    (Real.sin (κ*(t-n)):ℂ)^2 * Complex.I_mul_I

theorem simple_identity {n : ℤ} (hn : n % 36 ∈ residues) (t : ℝ) :
    (simpleExpansion n).value t * Real.sin (κ*(t-n)) =
      periodicProduct t * (κ * Real.cos (κ*(t-n))) := by
  have h := congrArg Complex.re (simple_complex n t)
  rw [Complex.re_mul_ofReal, Complex.re_mul_ofReal, Complex.sub_re,
    ← Expansion.value_eq, ← Expansion.value_eq, ← Expansion.value_eq,
    periodicExpansion_value, (periodicProduct_jets hn).1, sub_zero] at h
  exact h

theorem double_identity {n : ℤ} (hn : n % 36 ∈ residues) (t : ℝ) :
    (doubleExpansion n).value t * Real.sin (κ*(t-n))^2 = periodicProduct t * κ^2 := by
  have h := congrArg Complex.re (double_complex n t)
  rw [Complex.re_mul_ofReal, Complex.sub_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal,
    Complex.sub_re, ← Expansion.value_eq, ← Expansion.value_eq, ← Expansion.value_eq,
    ← Expansion.slope_eq, periodicExpansion_value, (periodicProduct_jets hn).1,
    (periodicProduct_jets hn).2.1, sub_zero, zero_mul, sub_zero] at h
  exact h

end Pole
end
end TriangularVortexLattices.ExactCertificates
