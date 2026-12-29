import ExactCertificates.TaylorSynthesis

/-!
# A differential equation for the transformed pole columns

The derivative in the frequency variable is a linear combination of
the first three radial jets. Integration over the original frequency
interval gives the radial differential equation with no quadrature
error beyond the two initial conditions.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Spectrum Pole Quadrature
open scoped Real
namespace Compact.Radial
set_option maxRecDepth 4400
set_option maxHeartbeats 2200000

def shift : ℝ := π * h
def scale : ℝ := beta^2 / π^2

def factor₀ (n t : ℝ) := n + scale * (shift^2*t - shift)
def factor₁ (t : ℝ) := scale * (1 - 2*shift*t)
def factor₂ (t : ℝ) := scale*t

def invWidth (y : ℝ) := (Quadrature.width y)⁻¹

theorem invWidth_deriv (y : ℝ) :
    HasDerivAt invWidth ((beta:ℂ)*Complex.I*(invWidth y)^2) y := by
  have hw : HasDerivAt (fun z : ℝ => Quadrature.width z)
      (-(beta:ℂ)*Complex.I) y := by
    refine (((hasDerivAt_id' y).ofReal_comp.mul_const Complex.I).const_sub
      (h:ℂ) |>.const_mul (beta:ℂ)).congr_deriv ?_
    simp
  have hn := width_nonzero (c := y) (Metric.mem_closedBall_self (x := (y:ℂ)) (by norm_num))
  refine (hw.inv hn).congr_deriv ?_
  unfold invWidth
  rw [inv_pow]
  ring

theorem rate_deriv (y : ℝ) :
    HasDerivAt (fun z => rate (invWidth z))
      (-(π:ℂ)*Complex.I*(invWidth y)^2) y := by
  refine ((((invWidth_deriv y).div_const (beta:ℂ)).const_sub (h:ℂ)).const_mul
    (π:ℂ)).congr_deriv ?_
  have hβ : (beta:ℂ) ≠ 0 := by exact_mod_cast beta_pos.ne'
  field_simp

private theorem radial_factor (n t : ℝ) (z : ℂ) :
    (factor₀ n t:ℂ) + (factor₁ t:ℂ) * rate z + (factor₂ t:ℂ) * rate z ^ 2 =
      n - (beta:ℂ)/π*z + z^2*t := by
  have hβ : (beta:ℂ) ≠ 0 := by exact_mod_cast beta_pos.ne'
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  unfold factor₀ factor₁ factor₂ scale shift rate
  push_cast
  field_simp
  ring

def plain (a : ℂ) (u n t y : ℝ) :=
  a * phase (u-y) n * invWidth y * Complex.exp (rate (invWidth y)*t)

private theorem plain_deriv (a : ℂ) (u n t y : ℝ) :
    HasDerivAt (plain a u n t)
      (-(π:ℂ)*Complex.I*((factor₀ n t:ℂ) + (factor₁ t:ℂ) * rate (invWidth y) +
         (factor₂ t:ℂ) * rate (invWidth y) ^ 2) * plain a u n t y) y := by
  have hp : HasDerivAt (fun z => phase (u-z) n)
      (-(π:ℂ)*Complex.I*n*phase (u-y) n) y := by
    refine (((((hasDerivAt_id' y).const_sub u).ofReal_comp.const_mul
      ((π:ℂ)*Complex.I)).mul_const (n:ℂ)).cexp).congr_deriv ?_
    simp only [phase,Complex.ofReal_neg,Complex.ofReal_one]
    ring
  have he := ((rate_deriv y).mul_const (t:ℂ)).cexp
  refine (((hp.const_mul a).mul (invWidth_deriv y)).mul he).congr_deriv ?_
  rw [radial_factor]
  simp only [plain,Pi.mul_apply]
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  ring

def mult : Order → ℝ → ℝ → ℂ
  | .simple,_,_ => 1
  | .double,u,y => (π:ℂ)*Complex.I*(u-y:ℝ)

def predecessor : Order → ℝ
  | .simple => 0
  | .double => 1

theorem mult_deriv (j : Order) (u y : ℝ) :
    HasDerivAt (mult j u) (-(π:ℂ)*Complex.I*(predecessor j:ℂ)) y := by
  cases j
  · simp only [predecessor,Complex.ofReal_zero,mul_zero]
    exact hasDerivAt_const y (1:ℂ)
  · refine (((hasDerivAt_id' y).const_sub u).ofReal_comp.const_mul
      ((π:ℂ)*Complex.I)).congr_deriv ?_
    simp [predecessor]

def primitive (j : Order) (a : ℂ) (u n t y : ℝ) :=
  plain a u n t y * mult j u y

theorem jet_eq (j : Order) (a : ℂ) (u n t y : ℝ) (k : ℕ) :
    jetWave true j a u n t k y =
      rate (invWidth y)^k * ((π:ℂ)*Complex.I) * primitive j a u n t y := by
  have he : poleAmplitude j u y = (π:ℂ)*Complex.I*mult j u y := by
    cases j
    · simp [poleAmplitude,mult]
    · rw [mult,← mul_assoc, mul_mul_mul_comm (π:ℂ),Complex.I_mul_I]
      simp only [poleAmplitude,Complex.ofReal_sub]
      ring
  rw [jetWave,coefficient,he]
  simp only [waveWidth,waveAmplitude,ite_true,primitive,plain,phase,invWidth,Complex.ofReal_sub]
  ring

theorem primitive_deriv (j : Order) (a : ℂ) (u n t y : ℝ) :
    HasDerivAt (primitive j a u n t)
      (-((factor₀ n t:ℂ) * jetWave true j a u n t 0 y +
         (factor₁ t:ℂ) * jetWave true j a u n t 1 y +
         (factor₂ t:ℂ) * jetWave true j a u n t 2 y +
         (predecessor j:ℂ) * jetWave true .simple a u n t 0 y)) y := by
  refine ((plain_deriv a u n t y).mul (mult_deriv j u y)).congr_deriv ?_
  simp only [jet_eq,primitive,mult]
  ring

theorem primitive_integral (j : Order) (a : ℂ) (u n t : ℝ) :
    primitive j a u n t u - primitive j a u n t 0 =
      -((factor₀ n t:ℂ) * (∫ y in (0:ℝ)..u, jetWave true j a u n t 0 y) +
        (factor₁ t:ℂ) * (∫ y in (0:ℝ)..u, jetWave true j a u n t 1 y) +
        (factor₂ t:ℂ) * (∫ y in (0:ℝ)..u, jetWave true j a u n t 2 y) +
        (predecessor j:ℂ) * (∫ y in (0:ℝ)..u, jetWave true .simple a u n t 0 y)) := by
  have hc (z : ℂ) (r : Order) (d : ℕ) :=
    continuous_const (y := z) |>.mul (jetWave_continuous true r a u n t d)
  have h₀ := hc (factor₀ n t) j 0
  have h₁ := hc (factor₁ t) j 1
  have h₂ := hc (factor₂ t) j 2
  have hs := hc (predecessor j) .simple 0
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := u) (fun y _ => primitive_deriv j a u n t y)
    ((((h₀.add h₁).add h₂).add hs).neg.intervalIntegrable 0 u)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_add,
    intervalIntegral.integral_add,intervalIntegral.integral_add] at hi
  · simpa only [intervalIntegral.integral_const_mul] using hi.symm
  · exact h₀.intervalIntegrable 0 u
  · exact h₁.intervalIntegrable 0 u
  · exact (h₀.add h₁).intervalIntegrable 0 u
  · exact h₂.intervalIntegrable 0 u
  · exact ((h₀.add h₁).add h₂).intervalIntegrable 0 u
  · exact hs.intervalIntegrable 0 u

end Compact.Radial
end
end TriangularVortexLattices.ExactCertificates
