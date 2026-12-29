import ExactIntegration.SquareTail
import ExactIntegration.SquareSignals
import ExactIntegration.SquarePhysical

/-!
# Enclosing the second physical threshold

We compare the two signed sums with the first six shells and a certified
absolute error for each remainder. Strict monotonicity of the physical
ratio then locates its unique crossing and the corresponding length ratio.
-/

noncomputable section
open SQ SQ.Torus Real Set

namespace Vortex

open SquareBounds SquareBounds.Shape

private def response (a : ℝ) (T : Torus) :=
  theta T (fun x => signal a x * G 1 x)

private theorem response_eq (T : Torus) {a : ℝ} (ha : 0 ≤ a) :
    response a T = √π * a * theta T (FG a) - 2/3 * theta T (G 1) := by
  unfold response theta FG
  rw [← tsum_mul_left,← tsum_mul_left,
    ← ((summable_FG T ha one_pos).mul_left (√π*a)).tsum_sub ((summable_G T one_pos).mul_left _)]
  apply tsum_congr
  intro k
  unfold signal amplitude F
  ring

private theorem response_diff {a : ℝ} (ha : 0 ≤ a) :
    response a squareTorus - response a triTorus = (b₂Ratio a - 2/3) * Δθ 1 := by
  rw [response_eq _ ha,response_eq _ ha,b₂Ratio,b₂,div_div_eq_mul_div,sub_mul,
    div_mul_cancel₀ _ (Δθ_pos le_rfl).ne']
  unfold Δθ Δ
  ring

private theorem d_beta_mul (x : ℝ) : d * (beta*x) = x := by
  change 1/beta*(beta*x) = x
  have hp := beta_pos
  field_simp

private theorem response_bound (B : Shape) {a : ℝ} (ha : 0 ≤ a) :
    |response a (cell B) - headSum B (fun t => signal a (d*t))| ≤ tailError B := by
  have h := signed_envelope B (fun t => signal a (d*t)) (fun t ht =>
    amplitude_bound (mul_nonneg ha (sqrt_nonneg _)))
  simp only [d_beta_mul] at h
  exact h

private theorem response_square {a : ℝ} (ha : 0 ≤ a) :
    |response a squareTorus - (signal a 0 + 4 * (signal a 1 * base square) +
      4 * (signal a 2 * base square^2) + 4 * (signal a 4 * base square^4) +
      8 * (signal a 5 * base square^5))| ≤ 0.00000000005 := by
  have h := response_bound square ha
  have h₁ : d*beta = 1 := by simpa using d_beta_mul 1
  simp only [cell,head_square,tailError,mul_zero,d_beta_mul,h₁] at h
  exact h

private theorem response_triangle {a : ℝ} (ha : 0 ≤ a) :
    |response a triTorus - (signal a 0 + 6 * (signal a d * base triangle) +
      6 * (signal a (d*3) * base triangle^3) + 6 * (signal a (d*4) * base triangle^4))|
      ≤ 0.00000000009 := by
  simpa only [cell,head_triangle,tailError,mul_zero,mul_one] using response_bound triangle ha

set_option maxHeartbeats 1200000

private theorem left_second_ratio : b₂Ratio 1.084443861 < 2/3 := by
  have ha : (0:ℝ) ≤ 1.084443861 := by norm_num
  have hs := (abs_le.mp (response_square ha)).2
  have ht := (abs_le.mp (response_triangle ha)).1
  have hs1 := mul_le_mul left_sq_1 square_exp_precise.2
    (base_pos _).le (by norm_num)
  have hs2 := mul_le_mul left_sq_2 (pow_le_pow_left₀ (base_pos _).le square_exp_precise.2 2)
    (pow_nonneg (base_pos _).le 2) (by norm_num)
  have hs4 := mul_le_mul left_sq_4 (pow_le_pow_left₀ (base_pos _).le square_exp_precise.2 4)
    (pow_nonneg (base_pos _).le 4) (by norm_num)
  have hs5 := mul_le_mul left_sq_5 (pow_le_pow_left₀ (base_pos _).le square_exp_precise.2 5)
    (pow_nonneg (base_pos _).le 5) (by norm_num)
  have ht1 := mul_le_mul left_tri_1 triangle_exp_precise.1
    (by norm_num) (by linarith [left_tri_1])
  have ht3 := mul_le_mul left_tri_3 (pow_le_pow_left₀ (by norm_num) triangle_exp_precise.1 3)
    (by norm_num) (by linarith [left_tri_3])
  have ht4 := mul_le_mul left_tri_4 (pow_le_pow_left₀ (by norm_num) triangle_exp_precise.1 4)
    (by norm_num) (by linarith [left_tri_4])
  have hresp : response 1.084443861 squareTorus - response 1.084443861 triTorus < 0 := by
    linarith only [hs,ht,hs1,hs2,hs4,hs5,ht1,ht3,ht4]
  rw [response_diff ha] at hresp
  exact sub_neg.mp (neg_of_mul_neg_left hresp (Δθ_pos le_rfl).le)

private theorem right_second_ratio : 2/3 < b₂Ratio 1.084443929 := by
  have ha : (0:ℝ) ≤ 1.084443929 := by norm_num
  have hs := (abs_le.mp (response_square ha)).1
  have ht := (abs_le.mp (response_triangle ha)).2
  have hs1 := mul_le_mul right_sq_1 square_exp_precise.1
    (by norm_num) (by linarith [right_sq_1])
  have hs2 := mul_le_mul right_sq_2 (pow_le_pow_left₀ (by norm_num) square_exp_precise.1 2)
    (by norm_num) (by linarith [right_sq_2])
  have hs4 := mul_le_mul right_sq_4 (pow_le_pow_left₀ (by norm_num) square_exp_precise.1 4)
    (by norm_num) (by linarith [right_sq_4])
  have hs5 := mul_le_mul right_sq_5 (pow_le_pow_left₀ (by norm_num) square_exp_precise.1 5)
    (by norm_num) (by linarith [right_sq_5])
  have ht1 := mul_le_mul right_tri_1 triangle_exp_precise.2
    (base_pos _).le (by norm_num)
  have ht3 := mul_le_mul right_tri_3 (pow_le_pow_left₀ (base_pos _).le triangle_exp_precise.2 3)
    (pow_nonneg (base_pos _).le 3) (by norm_num)
  have ht4 := mul_le_mul right_tri_4 (pow_le_pow_left₀ (base_pos _).le triangle_exp_precise.2 4)
    (pow_nonneg (base_pos _).le 4) (by norm_num)
  have hresp : 0 < response 1.084443929 squareTorus - response 1.084443929 triTorus := by
    linarith only [hs,ht,hs1,hs2,hs4,hs5,ht1,ht3,ht4]
  rw [response_diff ha] at hresp
  exact sub_pos.mp (pos_of_mul_pos_left hresp (Δθ_pos le_rfl).le)

/-- Both intervals for the positive square crossing in Theorem 2. -/
theorem criticalThickness₂_enclosure :
    1.08444386 < criticalThickness₂ ∧ criticalThickness₂ < 1.08444393 ∧
    0.61183193 < criticalThickness₂ / √π ∧ criticalThickness₂ / √π < 0.61183197 := by
  have hl := (b₂Ratio_strictMonoOn.lt_iff_lt (mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 1.084443861))
    criticalThickness₂_pos.le).mp (left_second_ratio.trans_eq b₂Ratio_criticalThickness₂.symm)
  have hh := (b₂Ratio_strictMonoOn.lt_iff_lt criticalThickness₂_pos.le
    (mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 1.084443929))).mp
      (b₂Ratio_criticalThickness₂.trans_lt right_second_ratio)
  have hp : 0 < √π := by positivity
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  refine ⟨by linarith,by linarith,?_,?_⟩ <;> linarith [sqrt_pi_enclosure.1,sqrt_pi_enclosure.2]

end Vortex
