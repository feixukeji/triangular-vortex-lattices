import ExactEnergy.AttractiveCorrection
import ExactCertificates.SpectralDeriv

/-!
# Explicit Gaussian estimates for the attractive correction

The frequency bounds are uniform on the whole integration band.
The numerical inequalities use rational enclosures and finite Taylor sums.
-/

open SQ MeasureTheory Set Filter Topology
open scoped Real
noncomputable section
namespace Vortex.Attractive

lemma beta_sq : beta^2 = 3/4 := by
  rw [beta,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

lemma beta_bounds : 0.866 ≤ beta ∧ beta ≤ 0.867 := by
  constructor <;> nlinarith [beta_sq, beta_pos]

def slow : ℝ := 4 * π / 21

def mid : ℝ := 24 * π / 85

def fast : ℝ := π / 3

def baseRate : ℝ := π / beta

lemma baseRate_bounds : 3.62 < baseRate ∧ baseRate < 3.63 := by
  rw [baseRate,lt_div_iff₀ beta_pos,div_lt_iff₀ beta_pos]
  constructor <;> linarith [Real.pi_gt_d4,Real.pi_lt_d4,beta_bounds.1,beta_bounds.2]

lemma slow_gap : 3 < baseRate - slow := by
  rw [slow]
  linarith [baseRate_bounds.1,Real.pi_lt_d4]

lemma G_one_base (x : ℝ) : G 1 x = Real.exp (-baseRate * (beta*x)) := by
  rw [baseRate,G]
  congr 1
  have h := beta_pos
  field_simp

lemma cross_bound {x : ℝ} (hx : 0 ≤ x) :
    |(cross.dual.profile x).re| ≤ 0.257 * Real.exp (-mid * (beta*x)) := by
  have hm : cross.dual.mass ≤ 0.257 := by
    refine cross.dual_mass.trans ?_
    change (beta * (9/2))⁻¹ * cross.mass ≤ _
    refine (mul_le_mul_of_nonneg_left (show cross.mass ≤ 1.001 from mass_weight)
      (inv_nonneg.mpr (mul_nonneg beta_pos.le (by norm_num)))).trans ?_
    rw [← div_eq_inv_mul, div_le_iff₀ (mul_pos beta_pos (by norm_num : (0:ℝ) < 9/2))]
    linarith [beta_bounds.1]
  have he : π * cross.dual.lower = mid * beta := by
    change π * (beta*(9/2) / (√(beta^2 * ((9/2)^2 + 1^2)))^2) = _
    rw [Real.sq_sqrt (by positivity),beta_sq,mid]
    ring
  refine (Complex.abs_re_le_norm _).trans ((cross.dual.profile_norm hx).trans ?_)
  rw [he,← neg_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le

lemma square_bound {x : ℝ} (hx : 0 ≤ x) :
    |(square.dual.profile x).re| ≤ 0.579 * Real.exp (-fast * (beta*x)) := by
  have hm : square.dual.mass ≤ 0.579 := by
    refine square.dual_mass.trans ?_
    change (beta * 2)⁻¹ * square.mass ≤ _
    refine (mul_le_mul_of_nonneg_left square_mass
      (inv_nonneg.mpr (mul_nonneg beta_pos.le (by norm_num)))).trans ?_
    rw [← div_eq_inv_mul, div_le_iff₀ (mul_pos beta_pos (by norm_num : (0:ℝ) < 2))]
    linarith [beta_bounds.1]
  have he : π * square.dual.lower = fast * beta := by
    change π * (beta*2 / (√(beta^2 * (2^2 + 2^2)))^2) = _
    rw [Real.sq_sqrt (by positivity),beta_sq,fast]
    ring
  refine (Complex.abs_re_le_norm _).trans ((square.dual.profile_norm hx).trans ?_)
  rw [he,← neg_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le

theorem correction_lower {x : ℝ} (hx : 0 ≤ x) :
    0.164 * Real.exp (-slow * (beta*x)) - 0.514 * Real.exp (-mid * (beta*x)) -
      0.579 * Real.exp (-fast * (beta*x)) ≤ correction.f x := by
  have he : G (7*beta)⁻¹ x = Real.exp (-slow * (beta*x)) := by
    rw [G,slow]
    congr 1
    have h := beta_pos
    field_simp
    linear_combination 28 * x * beta_sq
  have h₀ : 0.164 ≤ (7*beta)⁻¹ := by
    rw [← one_div,le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 7) beta_pos)]
    linarith [beta_bounds.2]
  rw [correction_f, he]
  linarith only [mul_le_mul_of_nonneg_right h₀ (Real.exp_pos (-slow * (beta*x))).le,
    (abs_le.mp (cross_bound hx)).2,(abs_le.mp (square_bound hx)).1]

private lemma exp_low : 1.1 * Real.exp 16.5 ≤ 2 * 10^7 := by
  have h₁ : Real.exp 16 ≤ 2.72^16 := by
    simpa only [Real.exp_one_pow,Nat.cast_ofNat] using
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans
        (by norm_num : (2.7182818286 : ℝ) ≤ 2.72)) 16
  have h₂ : Real.exp 0.5 ≤ 2 := by
    have h : Real.exp 0.5 * Real.exp 0.5 = Real.exp 1 := by rw [←Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_three]
  rw [show (16.5 : ℝ) = 16 + 0.5 by norm_num, Real.exp_add]
  linarith [mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)]

set_option maxHeartbeats 500000 in
private lemma exp_mid : Real.exp (-1.73) ≤ 0.178 := by
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.73) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

set_option maxHeartbeats 500000 in
private lemma exp_fast : Real.exp (-2.69) ≤ 0.068 := by
  rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.69) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private lemma low_rate {t r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 6) (hr : baseRate - r ≤ 2.75) :
    Real.exp (-r*t) ≤ Real.exp 16.5 * Real.exp (-baseRate*t) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hr ht]

private lemma mid_rate {t : ℝ} (ht : 6 ≤ t) :
    Real.exp (-mid*t) ≤ 0.178 * Real.exp (-slow*t) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_mid (Real.exp_pos _).le)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold mid slow
  nlinarith [Real.pi_gt_d4, mul_le_mul_of_nonneg_right Real.pi_gt_d4.le (show 0 ≤ t-6 by linarith)]

private lemma fast_rate {t : ℝ} (ht : 6 ≤ t) :
    Real.exp (-fast*t) ≤ 0.068 * Real.exp (-slow*t) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_fast (Real.exp_pos _).le)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold fast slow
  nlinarith [Real.pi_gt_d4, mul_le_mul_of_nonneg_right Real.pi_gt_d4.le (show 0 ≤ t-6 by linarith)]

/-- The low-frequency estimate in (hbounds). -/
theorem correction_low {x : ℝ} (hx : 0 ≤ x) (ht : beta*x ≤ 6) :
    -(2 * 10^7) * G 1 x ≤ correction.f x := by
  have ht₀ := mul_nonneg beta_pos.le hx
  have h₁ := low_rate ht₀ ht (show baseRate - mid ≤ 2.75 by
    rw [mid]; linarith [Real.pi_gt_d4,baseRate_bounds.2])
  have h₂ := low_rate ht₀ ht (show baseRate - fast ≤ 2.75 by
    rw [fast]; linarith [Real.pi_gt_d4,baseRate_bounds.2])
  rw [G_one_base]
  refine le_trans ?_ (correction_lower hx)
  linarith only [h₁,h₂,Real.exp_pos (-slow * (beta*x)),Real.exp_pos (-mid * (beta*x)),
    mul_le_mul_of_nonneg_right exp_low (Real.exp_pos (-baseRate*(beta*x))).le]

/-- The high-frequency estimate in (hbounds). -/
theorem correction_high {x : ℝ} (hx : 0 ≤ x) (ht : 6 ≤ beta*x) :
    0.03 * Real.exp (-slow*(beta*x)) ≤ correction.f x := by
  refine le_trans ?_ (correction_lower hx)
  linarith only [mid_rate ht,fast_rate ht,Real.exp_pos (-slow * (beta*x))]

end Vortex.Attractive
end
