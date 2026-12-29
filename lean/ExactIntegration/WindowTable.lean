import ExactIntegration.Mills
import ExactIntegration.Window
import ExactIntegration.Thickness
import ExactIntegration.SquareNumerics

/-!
# Inward rounding of the multicomponent window

The two endpoint comparisons both use an upper bound on the normalized
zeroth moment. The first moment follows from the exact recurrence. Each
rational inequality in the table is checked inside Lean.
-/

noncomputable section
open Real Set
namespace Vortex
open Mills SquareBounds

def WindowContains (K a c b : ℝ) := bMinus a K ≤ -c ∧ b ≤ bPlus a K

theorem WindowContains.subset {K a c b : ℝ} (h : WindowContains K a c b) :
    Icc (-c) b ⊆ Icc (bMinus a K) (bPlus a K) := Icc_subset_Icc h.1 h.2

private theorem window_criterion {K a c b : ℝ} (hK : 0 < K) (ha : 0 ≤ a)
    (hc : c * moment a K 0 ≤ 20) (hb : b * (moment a K 0 + moment a K 1/4) ≤ 1) :
    WindowContains K a c b := by
  rw [WindowContains,bMinus,bPlus,div_le_iff₀ (moment_pos ha hK 0),
    le_div_iff₀ (add_pos (moment_pos ha hK 0) (div_pos (moment_pos ha hK 1) (by norm_num)))]
  exact ⟨by linarith,hb⟩

private theorem R_squared (K : ℝ) (hK : 0 < K) : (R K)^2 = K * d := by
  rw [R_sq hK.le]
  change K / beta = K * (1 / beta)
  ring

private theorem window_zero {K c b : ℝ} (hK : 0 < K) (hc : 0 < c) (hb : 0 < b)
    (hc' : c^2 * (K * 1.15470053837926) ≤ 20^2)
    (hb' : b^2 * (K * 1.15470053837926) ≤ (8/9)^2) :
    WindowContains K 0 c b := by
  have hp := R_pos hK
  have hR : (R K)^2 ≤ K * 1.15470053837926 := by
    rw [R_squared K hK]
    exact mul_le_mul_of_nonneg_left d_enclosure.2 hK.le
  have h₀ : moment 0 K 0 = R K := by simp [moment_zero_eq le_rfl hK]
  have h₁ := moment_recurrence (le_refl (0:ℝ)) hK 0
  norm_num [h₀] at h₁
  apply window_criterion hK le_rfl
  · rw [h₀,← sq_le_sq₀ (by positivity) (by norm_num),mul_pow]
    exact (mul_le_mul_of_nonneg_left hR (sq_nonneg _)).trans hc'
  · have h : b * R K ≤ 8/9 := by
      rw [← sq_le_sq₀ (by positivity) (by norm_num),mul_pow]
      exact (mul_le_mul_of_nonneg_left hR (sq_nonneg _)).trans hb'
    rw [h₀,h₁]
    linarith

theorem scaled_zero_response {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    √π * a * moment a K 0 = response (a * R K) := by
  rw [moment_zero_eq ha hK,response]
  ring

theorem scaled_one_response {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    √π * a * moment a K 1 = ((a*R K)^2 + 1/2) * response (a * R K) - (a*R K)^2 := by
  have h := moment_recurrence ha hK 0
  norm_num at h
  rw [h,← scaled_zero_response ha hK]
  field_simp
  ring

private theorem window_positive {K a c b : ℝ} (n : ℕ) (hK : 0 < K) (ha : 0 < a)
    (hc : 0 < c) (hb : 0 < b)
    (hc' : c * high (a^2 * K * 1.15470053837926) n ≤ 20 * (1.7724538509 * a))
    (hb' : b * ((1 + (a^2 * K * 1.15470053837926 + 1/2)/4) *
      high (a^2 * K * 1.15470053837926) n - a^2 * K * 1.15470053837925/4)
      ≤ 1.7724538509 * a) :
    WindowContains K a c b := by
  have hR := R_pos hK
  have hq : 0 < √π*a := by positivity
  have hl : a^2 * K * 1.15470053837925 ≤ (a*R K)^2 := by
    rw [mul_pow,R_squared K hK,← mul_assoc]
    exact mul_le_mul_of_nonneg_left d_enclosure.1 (by positivity)
  have hu : (a*R K)^2 ≤ a^2 * K * 1.15470053837926 := by
    rw [mul_pow,R_squared K hK,← mul_assoc]
    exact mul_le_mul_of_nonneg_left d_enclosure.2 (by positivity)
  have he := upper_of_sq_le (mul_pos ha hR).le (by positivity) hu n
  have hp : 0 < response (a*R K) := by
    rw [← scaled_zero_response ha.le hK]
    exact mul_pos hq (moment_pos ha.le hK 0)
  have hπ := mul_le_mul_of_nonneg_right sqrt_pi_enclosure.1.le ha.le
  apply window_criterion hK ha.le
  · apply le_of_mul_le_mul_left _ hq
    rw [mul_left_comm,scaled_zero_response ha.le hK,mul_comm (√π*a)]
    exact ((mul_le_mul_of_nonneg_left he hc.le).trans hc').trans
      (mul_le_mul_of_nonneg_left hπ (by norm_num))
  · apply le_of_mul_le_mul_left _ hq
    rw [mul_one,mul_left_comm,mul_add,← mul_div_assoc,scaled_zero_response ha.le hK,
      scaled_one_response ha.le hK]
    refine le_trans ?_ (hb'.trans hπ)
    apply mul_le_mul_of_nonneg_left _ hb.le
    rw [show response (a*R K) + (((a*R K)^2 + 1/2) * response (a*R K) - (a*R K)^2) / 4 =
      (1 + ((a*R K)^2 + 1/2)/4) * response (a*R K) - (a*R K)^2/4 by ring]
    exact sub_le_sub (mul_le_mul (by gcongr) he hp.le (by positivity)) (by gcongr)

set_option maxHeartbeats 3000000 in
/-- The nine inward-rounded intervals of Table 2. -/
theorem repulsive_window_table :
    WindowContains 3 0 10.7456 0.4775 ∧
    WindowContains 4 0 9.3060 0.4136 ∧
    WindowContains 7 0 7.0347 0.3126 ∧
    WindowContains 3 1.3 49.5304 2.4386 ∧
    WindowContains 4 1.3 48.7419 2.4071 ∧
    WindowContains 7 1.3 47.6651 2.3647 ∧
    WindowContains 3 2 73.2984 3.6368 ∧
    WindowContains 4 2 72.7248 3.6145 ∧
    WindowContains 7 2 71.9630 3.5852 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply window_zero <;> norm_num
  · apply window_zero <;> norm_num
  · apply window_zero <;> norm_num
  · apply window_positive 5 <;> norm_num [high,lower,Mills.step]
  · apply window_positive 3 <;> norm_num [high,lower,Mills.step]
  · apply window_positive 3 <;> norm_num [high,lower,Mills.step]
  · apply window_positive 3 <;> norm_num [high,lower,Mills.step]
  · apply window_positive 3 <;> norm_num [high,lower,Mills.step]
  · apply window_positive 3 <;> norm_num [high,lower,Mills.step]

end Vortex
