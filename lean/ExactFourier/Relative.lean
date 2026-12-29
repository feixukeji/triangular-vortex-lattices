import Vortex.Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Holomorphic pair at fixed centre and arbitrary relative displacement -/

open SQ SQ.Torus
open scoped Real ComplexConjugate

namespace Vortex
noncomputable section

variable {T : Torus}

/-- Product of the holomorphic factors at the ends of the displacement `2h`. -/
def relPair (u : State T) (z h : ℂ) := hf u.u.fn (z + h) * hf u.u.fn (z - h)

theorem relPair_entire (u : State T) (z : ℂ) : Differentiable ℂ (relPair u z) := by
  have hf' : Differentiable ℂ (hf u.u.fn) := u.admissible.1
  unfold relPair
  fun_prop

theorem relPair_continuous (u : State T) : Continuous (Function.uncurry (relPair u)) := by
  have hf' : Continuous (hf u.u.fn) :=
    (show Differentiable ℂ (hf u.u.fn) from u.admissible.1).continuous
  change Continuous (fun w : ℂ × ℂ => relPair u w.1 w.2)
  unfold relPair
  fun_prop

/-- The Gaussian weight converts the squared holomorphic product to the physical density. -/
theorem relPair_norm (u : State T) (z h : ℂ) :
    ‖relPair u z h‖ ^ 2 =
      density u (z + h) * density u (z - h) * Real.exp (2 * π * ‖z‖ ^ 2 + 2 * π * ‖h‖ ^ 2) := by
  have hp := parallelogram_law_with_norm ℝ z h
  have he : 2 * π * ‖z‖ ^ 2 + 2 * π * ‖h‖ ^ 2 =
      (π * ‖z + h‖ ^ 2 / 2 + π * ‖z - h‖ ^ 2 / 2) +
      (π * ‖z + h‖ ^ 2 / 2 + π * ‖z - h‖ ^ 2 / 2) := by
    linear_combination -π * hp
  rw [he, Real.exp_add, Real.exp_add]
  simp only [relPair, SQ.hf, density, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  ring

theorem relPair_even (u : State T) (z h : ℂ) : relPair u z (-h) = relPair u z h := by
  rw [relPair, relPair, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

theorem relPair_odd_vanish (u : State T) (z : ℂ) {j : ℕ} (hj : Odd j) :
    iteratedDeriv j (relPair u z) 0 = 0 := by
  have he := iteratedDeriv_comp_neg j (relPair u z) 0
  rw [show (fun x => relPair u z (-x)) = relPair u z from funext (relPair_even u z),
    hj.neg_one_pow, neg_zero, neg_one_smul] at he
  linear_combination he / 2

end
end Vortex
