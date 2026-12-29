import ExactFourier.PairProject
import Vortex.PairDensity

/-! # The missing triangular angular modes -/

open SQ SQ.Torus

namespace Vortex
noncomputable section

private theorem fourthProjection_deriv {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ x, fourthProjection f x = 0) (m : ℕ) : iteratedDeriv (6 * m + 4) f 0 = 0 := by
  let j := 6 * m + 4
  have ht : triTau ^ 2 * triTau ^ j = 1 := by
    dsimp [j]
    rw [pow_add, pow_mul, triTau_six, one_pow, one_mul, ← pow_add]
    exact triTau_six
  have ht' : triTau ^ 4 * (triTau ^ 2) ^ j = 1 := by
    rw [← pow_mul, mul_comm 2 j, pow_mul, show triTau ^ 4 = (triTau ^ 2) ^ 2 by ring,
      ← mul_pow, ht, one_pow]
  have hc : ContDiff ℂ j f := hf.contDiff
  have h₁ : ContDiff ℂ j (fun x => triTau ^ 2 * f (triTau * x)) := by fun_prop
  have h₂ : ContDiff ℂ j (fun x => triTau ^ 4 * f (triTau ^ 2 * x)) := by fun_prop
  have he : iteratedDeriv j (fourthProjection f) 0 = 0 := by
    rw [funext h, iteratedDeriv_const, ite_self]
  unfold fourthProjection at he
  rw [iteratedDeriv_fun_add (hc.add h₁).contDiffAt h₂.contDiffAt,
    iteratedDeriv_fun_add hc.contDiffAt h₁.contDiffAt, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hc,
    iteratedDeriv_comp_const_mul hc] at he
  dsimp only at he
  rw [mul_zero, mul_zero, ← mul_assoc, ht,
    ← mul_assoc, ht'] at he
  change iteratedDeriv j f 0 = 0
  linear_combination he / 3

variable {T : Torus}

/-- Pointwise selection rule, before taking the period average. -/
theorem relPair_triangular_vanish (u : State T) (hu : Triangular u) (z : ℂ) (m : ℕ) :
    iteratedDeriv (6 * m + 4) (relPair u z) 0 = 0 :=
  fourthProjection_deriv (relPair_entire u z) (triangular_fourthProjection u hu z) m

theorem relativeMass_triangular (u : State T) (hu : Triangular u) (m : ℕ) :
    relativeMass u (6 * m + 4) = 0 :=
  relativeMass_zero_of_deriv u (fun z => relPair_triangular_vanish u hu z m)

/-- In Laguerre coordinates the triangular spectrum vanishes at 4, 10, 16, … -/
theorem B_triangular (u : State T) (hu : Triangular u) (m : ℕ) :
    B u (6 * m + 4) = 0 := by
  rw [B_eq_relativeMass]
  exact relativeMass_triangular u hu m

end
end Vortex
