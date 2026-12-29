module

public import ExactIntegration.Physical
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Rigorous location of the nonnegative-scattering crossing

Two Taylor polynomials bound the solution of the differential equation for
`√π erfcx` by a differential comparison. At rational `x = a R₁`, the scaled
moments obey recurrences with rational coefficients. This certifies the
two signs using exact arithmetic.
-/

@[expose] public section

noncomputable section

open Set Real

namespace Vortex

def evenCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => evenCoeff n / (n + 1 : ℝ)

def oddCoeff : ℕ → ℝ
  | 0 => 2
  | n + 1 => 2 * oddCoeff n / (2 * n + 3 : ℝ)

def evenSum : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun x ↦ evenSum n x + evenCoeff (n + 1) * x ^ (2 * (n + 1))

def oddSum : ℕ → ℝ → ℝ
  | 0 => fun x ↦ 2 * x
  | n + 1 => fun x ↦ oddSum n x + oddCoeff (n + 1) * x ^ (2 * (n + 1) + 1)

private theorem d_evenSum (n : ℕ) (x : ℝ) :
    HasDerivAt (evenSum n) (2 * x * (evenSum n x - evenCoeff n * x ^ (2*n))) x := by
  induction n with
  | zero => simpa [evenSum, evenCoeff] using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have hd := ((hasDerivAt_id' x).pow (2 * (n+1))).const_mul (evenCoeff (n+1))
    convert ih.fun_add hd using 1
    · rfl
    rw [evenSum, evenCoeff, show 2 * (n+1) - 1 = 2*n + 1 by omega, pow_succ]
    push_cast
    field_simp
    ring

private theorem d_oddSum (n : ℕ) (x : ℝ) :
    HasDerivAt (oddSum n) (2 + 2 * x * (oddSum n x - oddCoeff n * x ^ (2*n+1))) x := by
  induction n with
  | zero => simpa [oddSum, oddCoeff] using (hasDerivAt_id' x).const_mul 2
  | succ n ih =>
    have hd := ((hasDerivAt_id' x).pow (2 * (n+1)+1)).const_mul (oddCoeff (n+1))
    convert ih.fun_add hd using 1
    · rfl
    rw [oddSum, oddCoeff, show 2 * (n+1)+1 - 1 = 2*n + 1 + 1 by omega,
      pow_succ x (2*n+1)]
    push_cast
    field_simp
    ring

private def comparisonError (n m : ℕ) (x : ℝ) : ℝ :=
  exp (-(x ^ 2)) * (√π * evenSum n x - oddSum m x - √π * erfcx x)

private theorem d_comparisonError (n m : ℕ) (x : ℝ) :
    HasDerivAt (comparisonError n m)
      (exp (-(x ^ 2)) * 2 * x *
        (oddCoeff m * x ^ (2*m+1) - √π * evenCoeff n * x ^ (2*n))) x := by
  have he := ((hasDerivAt_id' x).pow 2).neg.exp
  have hp := (((d_evenSum n x).const_mul √π).fun_sub (d_oddSum m x)).fun_sub
    ((hasDerivAt_erfcx x).const_mul √π)
  convert he.fun_mul hp using 1
  · rfl
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have h : 0 < √π := by positivity
  field_simp
  ring

private theorem comparisonError_zero (n m : ℕ) : comparisonError n m 0 = 0 := by
  have he (k : ℕ) : evenSum k 0 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [evenSum, ih]
  have ho (k : ℕ) : oddSum k 0 = 0 := by
    induction k with
    | zero => simp [oddSum]
    | succ k ih => simp [oddSum, ih]
  simp [comparisonError, he, ho]

theorem sqrt_pi_enclosure : 1.7724538509 < √π ∧ √π < 1.7724538510 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d20]
  · nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.pi_lt_d20]

theorem Y_lower_at (n : ℕ) (hn : oddCoeff n * 3 ≤ √π * evenCoeff n)
    {x : ℝ} (hx : x ∈ Icc 0 3) :
    √π * evenSum n x - oddSum n x ≤ √π * erfcx x := by
  have hm : AntitoneOn (comparisonError n n) (Icc 0 3) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun y _ ↦ (d_comparisonError n n y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (d_comparisonError n n y).hasDerivWithinAt) ?_
    intro y hy
    obtain ⟨h₀,h₂⟩ := (show y ∈ Icc (0 : ℝ) 3 from interior_subset hy)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [sub_nonpos, pow_succ, ← mul_assoc, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ho : ∀ k, 0 ≤ oddCoeff k := by
      intro k
      induction k with
      | zero => norm_num [oddCoeff]
      | succ k ih => rw [oddCoeff]; positivity
    nlinarith [ho n]
  have h := hm (left_mem_Icc.mpr (by norm_num)) hx hx.1
  rw [comparisonError_zero, comparisonError] at h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (exp_pos _))

theorem Y_upper_at (n : ℕ) (hn : √π * 3 * evenCoeff (n+1) ≤ oddCoeff n)
    {x : ℝ} (hx : x ∈ Icc 0 3) :
    √π * erfcx x ≤ √π * evenSum (n+1) x - oddSum n x := by
  have hm : MonotoneOn (comparisonError (n+1) n) (Icc 0 3) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y _ ↦ (d_comparisonError (n+1) n y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (d_comparisonError (n+1) n y).hasDerivWithinAt) ?_
    intro y hy
    obtain ⟨h₀,h₂⟩ := (show y ∈ Icc (0 : ℝ) 3 from interior_subset hy)
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, show 2*(n+1) = 2*n+1+1 by omega, pow_succ y (2*n+1),
      ← mul_assoc, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have he : ∀ k, 0 ≤ evenCoeff k := by
      intro k
      induction k with
      | zero => norm_num [evenCoeff]
      | succ k ih => rw [evenCoeff]; positivity
    rw [mul_right_comm _ 3] at hn
    exact (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (sqrt_nonneg π) (he (n+1)))).trans hn
  have h := hm (left_mem_Icc.mpr (by norm_num)) hx hx.1
  rw [comparisonError_zero, comparisonError, mul_nonneg_iff_of_pos_left (exp_pos _),
    sub_nonneg] at h
  exact h

private theorem Y_lower {x : ℝ} (hx : x ∈ Icc 0 2) :
    √π * evenSum 13 x - oddSum 13 x ≤ √π * erfcx x := by
  have hm : AntitoneOn (comparisonError 13 13) (Icc 0 2) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun y _ ↦ (d_comparisonError 13 13 y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (d_comparisonError 13 13 y).hasDerivWithinAt) ?_
    intro y hy
    obtain ⟨h₀,h₂⟩ := (show y ∈ Icc (0 : ℝ) 2 from interior_subset hy)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [sub_nonpos, pow_succ, ← mul_assoc, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    norm_num [evenCoeff, oddCoeff]
    linarith [sqrt_pi_enclosure.1]
  have h := hm (left_mem_Icc.mpr (by norm_num)) hx hx.1
  rw [comparisonError_zero, comparisonError] at h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (exp_pos _))

private theorem Y_upper {x : ℝ} (hx : x ∈ Icc 0 2) :
    √π * erfcx x ≤ √π * evenSum 14 x - oddSum 13 x := by
  have hm : MonotoneOn (comparisonError 14 13) (Icc 0 2) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y _ ↦ (d_comparisonError 14 13 y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (d_comparisonError 14 13 y).hasDerivWithinAt) ?_
    intro y hy
    obtain ⟨h₀,h₂⟩ := (show y ∈ Icc (0 : ℝ) 2 from interior_subset hy)
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, show 2*14 = 2*13+1+1 by decide, pow_succ y (2*13+1),
      ← mul_assoc, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hpi : √π * y ≤ 1.7724538510 * 2 :=
      mul_le_mul sqrt_pi_enclosure.2.le h₂ h₀ (by norm_num)
    norm_num [evenCoeff, oddCoeff]
    linarith
  have h := hm (left_mem_Icc.mpr (by norm_num)) hx hx.1
  rw [comparisonError_zero, comparisonError, mul_nonneg_iff_of_pos_left (exp_pos _),
    sub_nonneg] at h
  exact h

private theorem left_Y_bound :
    (0.79279958 : ℝ) ≤ 1.141854677 * (√π * erfcx 1.141854677) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Y_lower (x := 1.141854677) (by constructor <;> norm_num)) (by norm_num))
  norm_num [evenSum, oddSum, evenCoeff, oddCoeff]
  linarith [sqrt_pi_enclosure.1]

private theorem right_Y_bound :
    1.1418547 * (√π * erfcx 1.1418547) ≤ (0.79279960 : ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (Y_upper (x := 1.1418547) (by constructor <;> norm_num)) (by norm_num)) ?_
  norm_num [evenSum, oddSum, evenCoeff, oddCoeff]
  linarith [sqrt_pi_enclosure.2]

private theorem beta_enclosure : 0.86602540378 < beta ∧ beta < 0.86602540379 := by
  unfold beta
  constructor
  · rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num
  rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem v_enclosure : 0.1378322238 < v ∧ v < 0.1378322239 := by
  unfold v
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith [beta_enclosure.1, beta_enclosure.2, Real.pi_gt_d20, Real.pi_lt_d20]

private theorem R_one_enclosure : 1.0745699318 < R 1 ∧ R 1 < 1.0745699319 := by
  unfold R
  rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt' (by norm_num), lt_div_iff₀ beta_pos,
    div_lt_iff₀ beta_pos]
  constructor <;> linarith [beta_enclosure.1, beta_enclosure.2]

/-- The scaled moments remove all square roots from the recurrence. -/
private def m (x : ℝ) (j : ℕ) : ℝ :=
  √π * (x / R 1) * moment (x / R 1) 1 j

private theorem m_zero {x : ℝ} (hx : 0 < x) : m x 0 = x * (√π * erfcx x) := by
  have hR := R_pos (show (0 : ℝ) < 1 by norm_num)
  rw [m, moment_zero_eq (div_pos hx hR).le zero_lt_one, div_mul_cancel₀ _ hR.ne']
  field_simp

private theorem m_pos {x : ℝ} (hx : 0 < x) (j : ℕ) : 0 < m x j := by
  have hd := div_pos hx (R_pos (show (0 : ℝ) < 1 by norm_num))
  exact mul_pos (mul_pos (by positivity) hd) (moment_pos hd.le zero_lt_one j)

private theorem m_rec {x : ℝ} (hx : 0 < x) (j : ℕ) :
    (j+1 : ℝ) * m x (j+1) =
      (j + (1/2 : ℝ)) * m x j - x^2 +
        x^2 * ∑ i ∈ Finset.range (j+1), m x i := by
  have hR := R_pos (show (0 : ℝ) < 1 by norm_num)
  have h := moment_recurrence (div_pos hx hR).le zero_lt_one j
  rw [div_mul_cancel₀ _ hR.ne'] at h
  have hs : √π * (x / R 1) * (x * R 1 / √π) = x ^ 2 := by field_simp
  unfold m
  rw [← Finset.mul_sum]
  linear_combination √π * (x / R 1) * h - hs

private theorem ratio_scaled {x : ℝ} (hx : 0 < x) :
    b₁Ratio (x / R 1) = m x 0 - m x 1 + v * m x 1 -
      (73 / 400 * (m x 1 - m x 2) +
       17 / 250 * (m x 2 - m x 3) +
       3 / 125 * (m x 3 - m x 4) +
       3 / 250 * (m x 4 - m x 5)) := by
  rw [b₁Ratio, b₁_eq_moments (div_pos hx (R_pos zero_lt_one)).le, div_inv_eq_mul]
  unfold m
  ring

private theorem left_ratio :
    b₁Ratio (1.141854677 / R 1) < 2/3 := by
  have hx : (0 : ℝ) < 1.141854677 := by norm_num
  rw [ratio_scaled hx]
  have hm := left_Y_bound
  rw [← m_zero hx] at hm
  have hv := mul_lt_mul_of_pos_right v_enclosure.2 (m_pos hx 1)
  have h₀ := m_rec hx 0
  have h₁ := m_rec hx 1
  have h₂ := m_rec hx 2
  have h₃ := m_rec hx 3
  have h₄ := m_rec hx 4
  norm_num [Finset.sum_range_succ] at h₀ h₁ h₂ h₃ h₄
  linarith

private theorem right_ratio :
    2/3 < b₁Ratio (1.1418547 / R 1) := by
  have hx : (0 : ℝ) < 1.1418547 := by norm_num
  rw [ratio_scaled hx]
  have hm := right_Y_bound
  rw [← m_zero hx] at hm
  have hv := mul_lt_mul_of_pos_right v_enclosure.1 (m_pos hx 1)
  have h₀ := m_rec hx 0
  have h₁ := m_rec hx 1
  have h₂ := m_rec hx 2
  have h₃ := m_rec hx 3
  have h₄ := m_rec hx 4
  norm_num [Finset.sum_range_succ] at h₀ h₁ h₂ h₃ h₄
  linarith

private theorem criticalThickness_aux :
    1.06261551 < criticalThickness ∧ criticalThickness < 1.06261554 := by
  have hR := R_pos (show (0 : ℝ) < 1 by norm_num)
  have ha := (b₁Ratio_strictMonoOn.lt_iff_lt
    (div_pos (show (0 : ℝ) < 1.141854677 by norm_num) hR).le criticalThickness_pos.le).mp
      (left_ratio.trans_eq b₁Ratio_criticalThickness.symm)
  have hb := (b₁Ratio_strictMonoOn.lt_iff_lt criticalThickness_pos.le
    (div_pos (show (0 : ℝ) < 1.1418547 by norm_num) hR).le).mp
      (b₁Ratio_criticalThickness.trans_lt right_ratio)
  constructor
  · refine lt_trans ?_ ha
    rw [lt_div_iff₀ hR]
    linarith [R_one_enclosure.2]
  · refine hb.trans ?_
    rw [div_lt_iff₀ hR]
    linarith [R_one_enclosure.1]

/-- The two certified intervals for the positive crossing `a₁⁺`. -/
theorem criticalThickness_enclosure :
    1.06261551 < criticalThickness ∧ criticalThickness < 1.06261558 ∧
    0.59951660 < criticalThickness / √π ∧ criticalThickness / √π < 0.59951664 := by
  obtain ⟨hl, hu⟩ := criticalThickness_aux
  have hp : 0 < √π := by positivity
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  refine ⟨hl, by linarith, ?_, ?_⟩ <;> linarith [sqrt_pi_enclosure.1, sqrt_pi_enclosure.2]

/-- The length ratio `ℓ_z / ℓ_B ≤ 0.5995` places the physical coupling inside
the guaranteed range at every nonnegative scattering length. -/
theorem physicalB_le_b₁_of_length_ratio {ℓz ℓB aS d : ℝ} (hz : 0 ≤ ℓz) (hB : 0 < ℓB)
    (hs : 0 ≤ aS) (hp : 0 < aS + 2*d) (h : ℓz / ℓB ≤ 0.5995) :
    physicalB (√π * ℓz / ℓB) aS d ≤ b₁ (√π * ℓz / ℓB) := by
  apply physicalB_le_b₁_of_nonneg (by positivity) hs hp
  rw [mul_div_assoc, mul_comm, ← le_div_iff₀ (show 0 < √π by positivity)]
  linarith [criticalThickness_enclosure.2.2.1]

theorem physicalB_zero_scattering_iff {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    physicalB a 0 d ≤ b₁ a ↔ a ≤ criticalThickness := by
  have h : physicalB a 0 d = 3 * √π / 2 * a := by
    rw [physicalB, zero_add]
    field_simp
  rw [h, le_criticalThickness_iff ha]

/-- A rational enclosure for the exact zero-thickness value from the moment
recurrence. -/
theorem b₁_zero_enclosure : 1.72146788 < b₁ 0 ∧ b₁ 0 < 1.72146789 := by
  have hR := R_pos (show (0 : ℝ) < 1 by norm_num)
  have hv := v_pos
  have hp : 0 < R 1 * (30187 / 64000 + v / 2) := by positivity
  have hlo : 1.0745699318 * (30187 / 64000 + 0.1378322238 / 2) ≤
      R 1 * (30187 / 64000 + v / 2) :=
    mul_le_mul R_one_enclosure.1.le (by linarith [v_enclosure.1])
      (by norm_num) hR.le
  have hhi : R 1 * (30187 / 64000 + v / 2) ≤
      1.0745699319 * (30187 / 64000 + 0.1378322239 / 2) :=
    mul_le_mul R_one_enclosure.2.le (by linarith [v_enclosure.2])
      (by positivity) (by norm_num)
  rw [b₁_zero, ← one_div, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

end Vortex

end
