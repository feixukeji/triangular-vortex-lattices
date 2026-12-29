import Mathlib.MeasureTheory.Integral.Gamma

/-! # Gaussian moments in the relative coordinate -/

open MeasureTheory
open scoped Real

namespace Vortex

/-- Radial Gaussian moments with respect to Lebesgue measure on the plane. -/
theorem integral_gaussian_moment (j : ℕ) {A : ℝ} (hA : 0 < A) :
    (∫ y : ℂ, ‖y‖ ^ (2 * j) * Real.exp (-A * ‖y‖ ^ 2)) =
      π * j.factorial / A ^ (j + 1) := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow
    (p := (↑(2:ℕ) : ℝ)) (q := ((2*j : ℕ) : ℝ)) (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) (2*j); linarith) hA
  have hq : (((2*j : ℕ) : ℝ) + 2) / (↑(2 : ℕ) : ℝ) = (j:ℝ) + 1 := by
    push_cast
    ring
  simp_rw [Real.rpow_natCast] at h
  rw [neg_div, hq, Real.Gamma_nat_eq_factorial, Real.rpow_neg hA.le,
    ← Nat.cast_add_one, Real.rpow_natCast] at h
  rw [h, Nat.cast_ofNat]
  ring

theorem integrable_gaussian_moment (j : ℕ) {A : ℝ} (hA : 0 < A) :
    Integrable (fun y : ℂ => ‖y‖ ^ (2 * j) * Real.exp (-A * ‖y‖ ^ 2)) := by
  by_contra hn
  have h := integral_undef hn
  rw [integral_gaussian_moment j hA] at h
  have h0 : 0 < π * j.factorial / A ^ (j + 1) := by positivity
  exact h0.ne' h

end Vortex
