module

public import ExactIntegration.Physical

/-!
# Multicomponent coupling window

The reciprocal upper endpoint is a combination of the first two moments.
The inequality 1+s ≤ 1+z gives a stronger comparison with the normalized
Gaussian integral, valid for every positive real scale K.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Vortex

def bMinus (a K : ℝ) : ℝ := -20 / moment a K 0

def bPlus (a K : ℝ) : ℝ := 1 / (moment a K 0 + moment a K 1 / 4)

theorem bMinus_neg {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) : bMinus a K < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (moment_pos ha hK 0)

theorem bPlus_pos {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) : 0 < bPlus a K :=
  div_pos one_pos (add_pos (moment_pos ha hK 0) (div_pos (moment_pos ha hK 1) (by norm_num)))

theorem moment_zero_strictMonoOn {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (fun K => moment a K 0) (Ioi 0) := by
  intro K hK L hL h
  dsimp only
  rw [moment_zero_eq ha hK,moment_zero_eq ha hL]
  apply F_strictMonoOn a (R_pos hK).le (R_pos hL).le
  apply Real.sqrt_lt_sqrt (div_nonneg (mem_Ioi.mp hK).le beta_pos.le)
  exact div_lt_div_of_pos_right h beta_pos

theorem inv_b₁_lt_moment_zero {a : ℝ} (ha : 0 ≤ a) :
    (b₁ a)⁻¹ < moment a 1 0 := by
  rw [b₁_eq_moments ha,inv_inv]
  have hv := mul_pos (show 0 < 1-v by linarith [v_lt_half]) (moment_pos ha one_pos 1)
  have h (j : ℕ) := moment_succ_lt ha one_pos j
  linarith [h 1,h 2,h 3,h 4]

theorem bPlus_lt_b₁ {a K : ℝ} (ha : 0 ≤ a) (hK : 1 ≤ K) : bPlus a K < b₁ a := by
  have h := zero_lt_one.trans_le hK
  have hb := b₁_pos ha
  rw [bPlus,one_div,inv_lt_comm₀ (add_pos (moment_pos ha h 0)
    (div_pos (moment_pos ha h 1) (by norm_num))) hb]
  exact lt_of_lt_of_le (inv_b₁_lt_moment_zero ha)
    (((moment_zero_strictMonoOn ha).monotoneOn one_pos h hK).trans
      (le_add_of_nonneg_right (div_nonneg (moment_pos ha h 1).le (by norm_num))))

theorem scaled_moment_sum_le_one {a K : ℝ} (ha : 0 < a) (hK : 0 < K) :
    √π * a * (moment a K 0 + moment a K 1) ≤ 1 := by
  have hx := mul_pos ha (R_pos hK)
  let f := fun z => (a * R K)^2 * rootDensity ((a * R K)^2 * z)
  have hi : (∫ z in Ioi (0:ℝ), f z) = 1 := by
    have h := integral_comp_mul_left_Ioi' rootDensity 0 (sq_pos_of_pos hx)
    rw [smul_eq_mul, mul_zero,integral_rootDensity,← integral_const_mul] at h
    exact h
  have hf : IntegrableOn f (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at hi
    exact zero_ne_one hi
  rw [moment,moment,← integral_add (integrableOn_moment ha.le hK 0)
    (integrableOn_moment ha.le hK 1),← integral_const_mul,← hi]
  apply setIntegral_mono_on (((integrableOn_moment ha.le hK 0).fun_add
    (integrableOn_moment ha.le hK 1)).const_mul _) hf measurableSet_Ioi
  intro z hz
  have hz' := mem_Ioi.mp hz
  have hs : s z ≤ z := div_le_self hz'.le (le_add_of_nonneg_right hz'.le)
  simp only [pow_zero,one_mul,pow_one]
  have hd := lambdaDensity_pos a hK hz'
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs hd.le)) (by positivity)) ?_
  apply le_of_eq
  unfold f
  rw [rootDensity, lambdaDensity, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le, neg_mul]
  have hR := R_pos hK
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]

theorem sqrt_pi_mul_lt_bPlus {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    √π * a < bPlus a K := by
  rcases ha.eq_or_lt with ha | ha
  · rw [← ha,mul_zero]
    exact bPlus_pos le_rfl hK
  have h := moment_pos ha.le hK 1
  rw [bPlus,lt_div_iff₀ (add_pos (moment_pos ha.le hK 0) (div_pos h (by norm_num)))]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) (by positivity))
    (scaled_moment_sum_le_one ha hK)

/-- In particular every coupling in the repulsive window belongs
to the one-component range. -/
theorem repulsive_window_bounds {a K : ℝ} (ha : 0 ≤ a) (hK : 1 ≤ K) :
    bMinus a K < 0 ∧ √π * a < bPlus a K ∧ bPlus a K < b₁ a :=
  ⟨bMinus_neg ha (one_pos.trans_le hK),sqrt_pi_mul_lt_bPlus ha (one_pos.trans_le hK),
    bPlus_lt_b₁ ha hK⟩

end Vortex
end
