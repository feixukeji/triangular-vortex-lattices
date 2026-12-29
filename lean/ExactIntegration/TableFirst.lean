import ExactIntegration.MomentExpansion
import ExactIntegration.ResponseBounds

/-!
# First threshold in Table 1

At rational endpoints in x = a R₁, the moment recurrence is a linear
system with rational coefficients. A certified bracket for the zeroth
moment controls its solution. Strict increase of the ratio then yields
outward enclosures in the original thickness variable.
-/

noncomputable section
open Real Set
namespace Vortex.SingleTable
open Mills

def Rounded (x b : ℝ) := b - 0.0000000005 < x ∧ x < b + 0.0000000005

theorem R_tight :
    1.074569931823541919 ≤ R 1 ∧ R 1 ≤ 1.074569931823541920 := by
  have he : R 1 ^ 4 = 4/3 := by
    rw [show 4 = (2:ℕ)*2 from rfl,pow_mul,R_sq zero_le_one,div_pow]
    have hb : beta^2 = 3/4 := by
      rw [beta,div_pow,Real.sq_sqrt (by norm_num)]; norm_num
    rw [hb]
    norm_num
  constructor
  · by_contra! h
    have ht := pow_lt_pow_left₀ h (R_pos one_pos).le (by decide : (4:ℕ) ≠ 0)
    linarith
  · by_contra! h
    have ht := pow_lt_pow_left₀ h (by norm_num) (by decide : (4:ℕ) ≠ 0)
    linarith

theorem v_tight : 0.13783222385544 < v ∧ v < 0.13783222385545 := by
  have hb : 0.866025403784438 < beta ∧ beta < 0.866025403784439 := by
    rw [beta,lt_div_iff₀ (by norm_num),div_lt_iff₀ (by norm_num),Real.lt_sqrt (by norm_num),
      Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [v,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith [hb.1,hb.2,pi_gt_d20,pi_lt_d20]

theorem b₁_row_zero : Rounded (b₁ 0) 1.721467886 := by
  have hh := mul_le_mul R_tight.2
    (show 30187/64000+v/2 ≤ 30187/64000+0.13783222385545/2 by linarith [v_tight.2])
    (by linarith [v_pos]) (by norm_num)
  have hl := mul_le_mul R_tight.1
    (show 30187/64000+0.13783222385544/2 ≤ 30187/64000+v/2 by linarith [v_tight.1])
    (by norm_num) (R_pos one_pos).le
  rw [Rounded,b₁_zero,← one_div,lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)]
  constructor <;> linarith

def combination (m : ℕ → ℝ) (w : ℝ) := m 0 - m 1 + w * m 1 -
  (73/400*(m 1-m 2) + 17/250*(m 2-m 3) + 3/125*(m 3-m 4) + 3/250*(m 4-m 5))

def ValidAt (x L H : ℝ) (P : ℝ → Prop) :=
  ∀ m : ℕ → ℝ, L ≤ m 0 → m 0 ≤ H →
    m 1 = 0.5*m 0 - x^2 + x^2*m 0 →
    2*m 2 = 1.5*m 1 - x^2 + x^2*(m 0+m 1) →
    3*m 3 = 2.5*m 2 - x^2 + x^2*(m 0+m 1+m 2) →
    4*m 4 = 3.5*m 3 - x^2 + x^2*(m 0+m 1+m 2+m 3) →
    5*m 5 = 4.5*m 4 - x^2 + x^2*(m 0+m 1+m 2+m 3+m 4) →
    ∀ y : ℝ, combination m 0.13783222385544 ≤ y → y ≤ combination m 0.13783222385545 → P y

private theorem valid_actual {x L H : ℝ} {P : ℝ → Prop} (hx : 0 < x)
    (h : response x ∈ Icc L H) (hv : ValidAt x L H P) : P (b₁Ratio (x/R 1)) := by
  have hR := R_pos (show (0:ℝ) < 1 from one_pos)
  have ha := div_pos hx hR
  let m := scaledMoment (x/R 1)
  have h₀ : m 0 = response x := by
    unfold m scaledMoment
    rw [moment_zero_eq ha.le one_pos,div_mul_cancel₀ _ hR.ne',response]
    field_simp
  have hm := scaledMoment_recurrence ha
  rw [div_mul_cancel₀ _ hR.ne'] at hm
  have h₁ := hm 0
  have h₂ := hm 1
  have h₃ := hm 2
  have h₄ := hm 3
  have h₅ := hm 4
  norm_num [Finset.sum_range_succ] at h₁ h₂ h₃ h₄ h₅
  have he : b₁Ratio (x/R 1) = combination m v := by
    rw [b₁Ratio,b₁_eq_moments ha.le,div_inv_eq_mul]
    unfold combination m scaledMoment
    ring
  have hp : 0 < m 1 := scaledMoment_pos ha 1
  rw [← h₀] at h
  rw [he]
  refine hv m h.1 h.2 ?_ ?_ ?_ ?_ ?_ _ ?_ ?_
  · unfold m; linarith only [h₁]
  · unfold m; linarith only [h₂]
  · unfold m; linarith only [h₃]
  · unfold m; linarith only [h₄]
  · unfold m; linarith only [h₅]
  · unfold combination; linarith [mul_le_mul_of_nonneg_right v_tight.1.le hp.le]
  · unfold combination; linarith [mul_le_mul_of_nonneg_right v_tight.2.le hp.le]

theorem first_criterion {a b : ℝ} (L H : ℝ) (ha : 0 < a) (hb : 0.0000000005 < b)
    (hr : ResponseRange (a*1.074569931823541919) (a*1.074569931823541920) L H)
    (hl : ValidAt (a*1.074569931823541919) L H
      (fun y => 1.77245385090551602731*a < (b+0.0000000005)*y))
    (hh : ValidAt (a*1.074569931823541920) L H
      (fun y => (b-0.0000000005)*y < 1.77245385090551602729*a)) :
    Rounded (b₁ a) b := by
  let l := a*1.074569931823541919
  let h := a*1.074569931823541920
  have hR := R_pos (show (0:ℝ) < 1 from one_pos)
  have h₁ : 0 < l := by unfold l; positivity
  have h₂ : l/R 1 ≤ a := (div_le_iff₀ hR).mpr (mul_le_mul_of_nonneg_left R_tight.1 ha.le)
  have h₃ : a ≤ h/R 1 := (le_div_iff₀ hR).mpr (mul_le_mul_of_nonneg_left R_tight.2 ha.le)
  have h₄ : l ≤ h := mul_le_mul_of_nonneg_left (by norm_num) ha.le
  have h₅ := h₁.trans_le h₄
  have hs := valid_actual h₁ (hr.mem h₁.le ⟨le_rfl,h₄⟩) hl
  have ht := valid_actual h₅ (hr.mem h₁.le ⟨h₄,le_rfl⟩) hh
  have hs' := (b₁Ratio_strictMonoOn.monotoneOn (div_pos h₁ hR).le ha.le h₂)
  have ht' := (b₁Ratio_strictMonoOn.monotoneOn ha.le (div_pos h₅ hR).le h₃)
  have hi : (b - 0.0000000005) * b₁Ratio a < √π*a :=
    ((mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hb.le)).trans_lt ht).trans
      (mul_lt_mul_of_pos_right sqrt_pi_tight.1 ha)
  have hj : √π*a < (b + 0.0000000005) * b₁Ratio a :=
    (mul_lt_mul_of_pos_right sqrt_pi_tight.2 ha).trans
      (hs.trans_le (mul_le_mul_of_nonneg_left hs' (by linarith)))
  rw [b₁Ratio,← mul_div_assoc,div_lt_iff₀ (b₁_pos ha.le)] at hi
  rw [b₁Ratio,← mul_div_assoc,lt_div_iff₀ (b₁_pos ha.le)] at hj
  constructor
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ √π*a by positivity)
    linarith
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ √π*a by positivity)
    linarith

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem b₁_row_0_2 : Rounded (b₁ 0.2) 1.857749452 := by
  apply first_criterion 0.303658209363709 0.303658209363710 (by norm_num) (by norm_num)
  · apply ResponseRange.taylor 13 (by constructor <;> norm_num) (by constructor <;> norm_num)
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.1]
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.2]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]
  all_goals
    intro m hl hh h₁ h₂ h₃ h₄ h₅ y hy hy'
    unfold combination at hy hy'
    linarith

theorem b₁_row_0_4 : Rounded (b₁ 0.4) 2.039028467 := by
  apply first_criterion 0.497881366312839 0.497881366312840 (by norm_num) (by norm_num)
  · apply ResponseRange.taylor 13 (by constructor <;> norm_num) (by constructor <;> norm_num)
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.1]
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.2]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]
  all_goals
    intro m hl hh h₁ h₂ h₃ h₄ h₅ y hy hy'
    unfold combination at hy hy'
    linarith

theorem b₁_row_0_8 : Rounded (b₁ 0.8) 2.487826003 := by
  apply first_criterion 0.714923890166009 0.714923890166011 (by norm_num) (by norm_num)
  · apply ResponseRange.taylor 15 (by constructor <;> norm_num) (by constructor <;> norm_num)
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.1]
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.2]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]
  all_goals
    intro m hl hh h₁ h₂ h₃ h₄ h₅ y hy hy'
    unfold combination at hy hy'
    linarith

theorem b₁_row_1_3 : Rounded (b₁ 1.3) 3.150695746 := by
  apply first_criterion 0.840098130973803 0.840098130973805 (by norm_num) (by norm_num)
  · apply ResponseRange.taylor 22 (by constructor <;> norm_num) (by constructor <;> norm_num)
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.1]
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.2]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]
  all_goals
    intro m hl hh h₁ h₂ h₃ h₄ h₅ y hy hy'
    unfold combination at hy hy'
    linarith

theorem b₁_row_2 : Rounded (b₁ 2) 4.188472565 := by
  apply first_criterion 0.915550288000381 0.915550288000383 (by norm_num) (by norm_num)
  · apply ResponseRange.taylor 33 (by constructor <;> norm_num) (by constructor <;> norm_num)
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.1]
    · norm_num [evenCoeff,oddCoeff]; linarith [sqrt_pi_tight.2]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]
    · norm_num [evenSum,oddSum,evenCoeff,oddCoeff]
  all_goals
    intro m hl hh h₁ h₂ h₃ h₄ h₅ y hy hy'
    unfold combination at hy hy'
    linarith

theorem b₁_row_4 : Rounded (b₁ 4) 7.457973349 := by
  apply first_criterion 0.974882303817565491 0.974882303817565492 (by norm_num) (by norm_num)
  · apply ResponseRange.fraction 12 <;> norm_num [low,high,lower,Mills.step]
  all_goals
    intro m hl hh h₁ h₂ h₃ h₄ h₅ y hy hy'
    unfold combination at hy hy'
    linarith

theorem b₁_row_10 : Rounded (b₁ 10) 17.879710325 := by
  apply first_criterion 0.9957249406732310295326 0.9957249406732310295406 (by norm_num) (by norm_num)
  · apply ResponseRange.fraction 7 <;> norm_num [low,high,lower,Mills.step]
  all_goals
    intro m hl hh h₁ h₂ h₃ h₄ h₅ y hy hy'
    unfold combination at hy hy'
    linarith

end Vortex.SingleTable
