module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A Lean-checked core of the triangular-vortex certificate

The paper's full ground-state theorem combines lowest-Landau-level analysis,
Poisson/Fourier identities, rigidity, and computer-assisted interval bounds.
This file formalizes two exact algebraic ingredients used by that argument:

* the Eisenstein/triangular quadratic form `i² + i j + j²` is nonnegative,
  and vanishes only at the origin;
* the polynomial certificate `C(s)` from (poly) is strictly positive for
  `0 ≤ s ≤ 1` whenever the physical parameter `v` is positive.

All decimal coefficients are represented by exact rationals.
-/

namespace TriangularVortexLattices

noncomputable section

/-- The squared norm of an Eisenstein-integer coordinate pair. -/
def triNorm (i j : ℤ) : ℤ := i ^ 2 + i * j + j ^ 2

/-- The triangular norm is a sum of two squares after clearing denominators. -/
theorem four_mul_triNorm (i j : ℤ) :
    4 * triNorm i j = (2 * i + j) ^ 2 + 3 * j ^ 2 := by
  simp [triNorm]
  ring

/-- Every triangular shell index is nonnegative. -/
theorem triNorm_nonneg (i j : ℤ) : 0 ≤ triNorm i j := by
  have h := four_mul_triNorm i j
  have hs₁ : 0 ≤ (2 * i + j) ^ 2 := sq_nonneg (2 * i + j)
  have hs₂ : 0 ≤ 3 * j ^ 2 := by positivity
  nlinarith

/-- The only zero triangular shell is the origin. -/
theorem triNorm_eq_zero_iff (i j : ℤ) : triNorm i j = 0 ↔ i = 0 ∧ j = 0 := by
  constructor
  · intro h
    have hsum : (2 * i + j) ^ 2 + 3 * j ^ 2 = 0 := by
      rw [← four_mul_triNorm i j, h]
      norm_num
    have hj_sq : j ^ 2 = 0 := by nlinarith [sq_nonneg (2 * i + j)]
    have hj : j = 0 := sq_eq_zero_iff.mp hj_sq
    have hi : i = 0 := by
      have : (2 * i + j) ^ 2 = 0 := by simpa [hj] using hsum
      have hlin : 2 * i + j = 0 := sq_eq_zero_iff.mp this
      omega
    exact ⟨hi, hj⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [triNorm]

/-- The norm is strictly positive away from the origin. -/
theorem triNorm_pos {i j : ℤ} (h : i ≠ 0 ∨ j ≠ 0) : 0 < triNorm i j := by
  have hne : triNorm i j ≠ 0 := by
    intro hz
    have horig : i = 0 ∧ j = 0 := (triNorm_eq_zero_iff i j).mp hz
    exact h.elim (fun hi => hi horig.1) (fun hj => hj horig.2)
  exact lt_of_le_of_ne (triNorm_nonneg i j) (Ne.symm hne)

/-- The polynomial `p` in the paper's certificate. -/
def p (s : ℝ) : ℝ :=
  (73 / 400 : ℝ) + (17 / 250) * s + (3 / 125) * s ^ 2 + (3 / 250) * s ^ 3

/-- The certificate polynomial `C(s)` from equation (poly). -/
def C (v s : ℝ) : ℝ := 1 - s + v * s - s * (1 - s) * p s

/-- On `[0,1]`, the certificate polynomial `p` is nonnegative. -/
theorem p_nonneg {s : ℝ} (hs₀ : 0 ≤ s) : 0 ≤ p s := by
  dsimp [p]
  positivity

/-- On `[0,1]`, `p` is bounded by its coefficient sum `573/2000`. -/
theorem p_le_sum {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    p s ≤ (573 / 2000 : ℝ) := by
  have hs₂ : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (s - 1)]
  have hs₃ : s ^ 3 ≤ 1 := by
    have hpow : s ^ 3 ≤ s ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs₁)]
    nlinarith
  dsimp [p]
  have h₁ : (17 / 250 : ℝ) * s ≤ 17 / 250 := by
    calc
      (17 / 250 : ℝ) * s ≤ (17 / 250 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hs₁ (by norm_num)
      _ = 17 / 250 := by ring
  have h₂ : (3 / 125 : ℝ) * s ^ 2 ≤ 3 / 125 := by
    calc
      (3 / 125 : ℝ) * s ^ 2 ≤ (3 / 125 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hs₂ (by norm_num)
      _ = 3 / 125 := by ring
  have h₃ : (3 / 250 : ℝ) * s ^ 3 ≤ 3 / 250 := by
    calc
      (3 / 250 : ℝ) * s ^ 3 ≤ (3 / 250 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hs₃ (by norm_num)
      _ = 3 / 250 := by ring
  nlinarith [h₁, h₂, h₃]

/-- The cubic factor in the certificate never reaches one on `[0,1]`. -/
theorem s_mul_p_lt_one {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    s * p s < 1 := by
  have hp : 0 ≤ p s := p_nonneg hs₀
  have hpsum : p s ≤ (573 / 2000 : ℝ) := p_le_sum hs₀ hs₁
  have hsp : s * p s ≤ (573 / 2000 : ℝ) := by
    nlinarith [mul_nonneg hs₀ hp, mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith) hp]
  nlinarith

/-- The exact pointwise positivity needed for the paper's `b₁` denominator. -/
theorem C_pos {v s : ℝ} (hv : 0 < v) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    0 < C v s := by
  have hsp : s * p s < 1 := s_mul_p_lt_one hs₀ hs₁
  have hfactor : 0 < 1 - s * p s := by linarith
  by_cases hs : s = 1
  · subst hs
    simp [C]
    exact hv
  · have hleft : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs₁ hs)
    have hprod : 0 < (1 - s) * (1 - s * p s) := mul_pos hleft hfactor
    have hrewrite : C v s = (1 - s) * (1 - s * p s) + v * s := by
      dsimp [C]
      ring
    rw [hrewrite]
    have hvs : 0 ≤ v * s := mul_nonneg (le_of_lt hv) hs₀
    linarith

/-- A convenient combined statement for the two exact algebraic ingredients. -/
theorem core_certificate
    {v s : ℝ} (hv : 0 < v) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (i j : ℤ) :
    0 < C v s ∧ 0 ≤ triNorm i j :=
  ⟨C_pos hv hs₀ hs₁, triNorm_nonneg i j⟩

end
end TriangularVortexLattices

