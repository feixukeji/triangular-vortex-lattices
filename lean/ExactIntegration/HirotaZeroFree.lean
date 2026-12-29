import ExactFourier.Hirota
import ExactIntegration.EntireBound

/-!
# Zero-free entire solutions of the fourth Hirota equation

The second logarithmic derivative satisfies P″ = −6P². This uses only
quotients of derivatives of the original function, so no choice of a
global complex logarithm is needed.
-/

noncomputable section
namespace Vortex.Hirota

private def ratio (F : ℂ → ℂ) (k : ℕ) (z : ℂ) := iteratedDeriv k F z / F z

private def second (F : ℂ → ℂ) (z : ℂ) := ratio F 2 z - ratio F 1 z ^ 2

private def third (F : ℂ → ℂ) (z : ℂ) :=
  ratio F 3 z - 3 * ratio F 1 z * ratio F 2 z + 2 * ratio F 1 z ^ 3

variable {F : ℂ → ℂ}

private theorem ratio_deriv (hd : Differentiable ℂ F) (hn : ∀ z, F z ≠ 0) (k : ℕ) (z : ℂ) :
    HasDerivAt (ratio F k) (ratio F (k+1) z - ratio F k z * ratio F 1 z) z := by
  have hs : Differentiable ℂ (iteratedDeriv k F) :=
    ContDiff.differentiable_iteratedDeriv k (hd.contDiff (n := ⊤)) (by simp)
  apply (((hs z).hasDerivAt.div (hd z).hasDerivAt (hn z))).congr_deriv
  simp only [ratio, iteratedDeriv_succ, iteratedDeriv_zero]
  have he := hn z
  field_simp

private theorem log_deriv (hd : Differentiable ℂ F) (hn : ∀ z, F z ≠ 0) (z : ℂ) :
    HasDerivAt (ratio F 1) (second F z) z := by
  simpa only [second, sq] using ratio_deriv hd hn 1 z

private theorem second_deriv (hd : Differentiable ℂ F) (hn : ∀ z, F z ≠ 0) (z : ℂ) :
    HasDerivAt (second F) (third F z) z := by
  apply ((ratio_deriv hd hn 2 z).sub ((log_deriv hd hn z).pow 2)).congr_deriv
  norm_num [third, second]
  ring

private theorem equation (h : Hirota F) (hn : ∀ z, F z ≠ 0) (z : ℂ) :
    ratio F 4 z - 4 * ratio F 1 z * ratio F 3 z + 3 * ratio F 2 z * ratio F 2 z = 0 := by
  have he := hn z
  unfold ratio
  field_simp
  linear_combination h z

private theorem third_deriv (h : Hirota F) (hd : Differentiable ℂ F) (hn : ∀ z, F z ≠ 0)
    (z : ℂ) : HasDerivAt (third F) (-6 * second F z ^ 2) z := by
  have h₁ := log_deriv hd hn z
  have h₂ := ratio_deriv hd hn 2 z
  have h₃ := ratio_deriv hd hn 3 z
  apply ((h₃.sub ((h₁.const_mul 3).mul h₂)).add ((h₁.pow 3).const_mul 2)).congr_deriv
  norm_num [second]
  linear_combination equation h hn z

private theorem second_zero (h : Hirota F) (hd : Differentiable ℂ F) (hn : ∀ z, F z ≠ 0)
    (z : ℂ) : second F z = 0 := by
  apply entire_quadratic_zero (fun y => (second_deriv hd hn y).differentiableAt) _ z
  intro y
  rw [show (2:ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (second F) = third F from funext fun w => (second_deriv hd hn w).deriv]
  exact (third_deriv h hd hn y).deriv

/-- Every entire, zero-free solution is the exponential of an affine function. -/
theorem zeroFree (h : Hirota F) (hd : Differentiable ℂ F) (hn : ∀ z, F z ≠ 0) :
    ∃ A b : ℂ, ∀ z, F z = A * Complex.exp (b*z) := by
  let b := ratio F 1 0
  have hb (z : ℂ) : deriv F z = b * F z := by
    have he : ratio F 1 z = b := is_const_of_deriv_eq_zero
      (fun w => (log_deriv hd hn w).differentiableAt)
      (fun w => (log_deriv hd hn w).deriv.trans (second_zero h hd hn w)) z 0
    rw [ratio, iteratedDeriv_one] at he
    exact (div_eq_iff (hn z)).mp he
  let H := fun z : ℂ => F z * Complex.exp (-(b*z))
  have hH (z : ℂ) : HasDerivAt H 0 z := by
    apply ((hd z).hasDerivAt.mul ((hasDerivAt_id' z).const_mul b).neg.cexp).congr_deriv
    rw [hb]
    ring
  refine ⟨F 0,b,fun z => ?_⟩
  have he : H z = H 0 := is_const_of_deriv_eq_zero
    (fun w => (hH w).differentiableAt) (fun w => (hH w).deriv) z 0
  simp only [H, mul_zero, Complex.exp_zero, div_one, Complex.exp_neg,
    ← div_eq_mul_inv] at he
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp he

end Vortex.Hirota
