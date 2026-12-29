import ExactEnergy.AttractiveRates
import ExactEnergy.Attractive
import ExactIntegration.Comparison

/-!
# Strict attraction and the cutoff radius

The small and large frequency estimates follow by comparing the positive
rational mixture before integration. This also quantifies the fraction
of the scalar contact gap available at the attractive threshold.
-/

open SQ MeasureTheory Set Filter Topology
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates
open scoped Real
noncomputable section
namespace Vortex.Attractive

variable {K : ℕ} {a b α T t x : ℝ}

def kappa (K : ℕ) (α : ℝ) := min 1 (cAlpha K α / (((K : ℝ) - 1)*|α|))

def cutoff (K : ℕ) (α : ℝ) := 9 + (1/3) * Real.log (1 / kappa K α)

def threshold (a : ℝ) (K : ℕ) (α : ℝ) := 1 / F a (R (cutoff K α))

def delta (a T : ℝ) := moment a 1 1 / F a (R T)

def tau (a : ℝ) (K : ℕ) (α : ℝ) := (1 / 10^9) * delta a (cutoff K α) * kappa K α

lemma kappa_pos (hK : 1 < K) (hlo : criticalAlpha K < α) (hhi : α < 0) : 0 < kappa K α := by
  have hc : 0 < cAlpha K α := (cAlpha_critical hK).symm.trans_lt (cAlpha_strictMono hK hlo)
  have hk : 0 < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hK)
  have hn := abs_pos.mpr hhi.ne
  unfold kappa
  positivity

lemma kappa_le (K : ℕ) (α : ℝ) : kappa K α ≤ 1 := min_le_left _ _

lemma kappa_budget (hK : 1 < K) (hhi : α < 0) :
    kappa K α * (((K : ℝ) - 1) * |α|) ≤ cAlpha K α := by
  have hk : 0 < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hK)
  exact (le_div_iff₀ (mul_pos hk (abs_pos.mpr hhi.ne))).mp (min_le_right _ _)

lemma cutoff_ge (hk : 0 < kappa K α) : 9 ≤ cutoff K α := by
  unfold cutoff
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Real.log_nonneg ((one_le_div hk).mpr (kappa_le K α))))

lemma cutoff_pos (hk : 0 < kappa K α) : 0 < cutoff K α := by linarith [cutoff_ge hk]

lemma delta_pos (ha : 0 ≤ a) (hT : 0 < T) : 0 < delta a T :=
  div_pos (moment_pos ha one_pos _) (F_pos (R_pos hT))

lemma tau_pos (ha : 0 ≤ a) (hk : 0 < kappa K α) : 0 < tau a K α := by
  have hd := delta_pos ha (cutoff_pos hk)
  unfold tau
  positivity

lemma threshold_pos (a : ℝ) (hk : 0 < kappa K α) : 0 < threshold a K α :=
  one_div_pos.mpr (F_pos (R_pos (cutoff_pos hk)))

theorem threshold_gt (ha : 0 ≤ a) (hk : 0 < kappa K α) :
    √π * a < threshold a K α := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact threshold_pos _ hk
  have hr := R_pos (cutoff_pos hk)
  rw [threshold,lt_div_iff₀ (F_pos hr),mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < √π * a)).mp (F_lt_inv h hr.le)

theorem threshold_zero (K : ℕ) (α : ℝ) : threshold 0 K α = √(beta / cutoff K α) := by
  rw [threshold, F_zero_thickness, R, one_div, ← Real.sqrt_inv, inv_div]

lemma U_low {c : ℝ} (hc : 0 < c) (hc' : c < 1) (ht : 0 ≤ t) (ht' : t ≤ 6) (hT : 9 ≤ T) :
    (1/18) * c ≤ U c T - U c t := by
  have h₁ := D_pos hc hc'.le ht
  have h₂ := D_pos hc hc'.le (show 0 ≤ T by linarith)
  have hd : D c t ≤ 6 := by unfold D; nlinarith
  have hD : D c T ≤ T := by unfold D; nlinarith
  have h := mul_le_mul hD hd h₁.le (by linarith)
  rw [U_sub_U h₁.ne' h₂.ne',le_div_iff₀ (mul_pos h₂ h₁)]
  rw [mul_comm (1/18),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hc.le

lemma U_tail {c : ℝ} (hc : 0 < c) (hc' : c < 1) (hT : 9 ≤ T) (ht : T ≤ t) :
    -(t-T) * c ≤ U c T - U c t := by
  have h₁ : 1 ≤ D c t := by unfold D; nlinarith
  have h₂ : 1 ≤ D c T := by unfold D; nlinarith
  have hp := one_le_mul_of_one_le_of_one_le h₂ h₁
  rw [U_sub_U (zero_lt_one.trans_le h₁).ne' (zero_lt_one.trans_le h₂).ne',
    le_div_iff₀ (zero_lt_one.trans_le hp)]
  exact (mul_le_mul_of_nonpos_left hp (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr ht)) hc.le)).trans_eq (by ring)

lemma F_at_R (ha : 0 ≤ a) (hT : 0 ≤ T) :
    F a (R T) = ∫ z in Ioi (0:ℝ), U (s z) T * lambdaDensity a 1 z := by
  rw [F_eq_U_integral_one ha (show 0 ≤ R T from Real.sqrt_nonneg _),R_sq hT,
    mul_div_cancel₀ _ beta_pos.ne']

lemma F_difference (ha : 0 ≤ a) (hx : 0 ≤ x) (hT : 0 ≤ T) {m : ℝ}
    (h : ∀ c : ℝ, 0 < c → c < 1 → m*c ≤ U c T - U c (beta*x)) :
    m * moment a 1 1 ≤ F a (R T) - F a (√x) := by
  have ht := mul_nonneg beta_pos.le hx
  rw [F_at_R ha hT, F_eq_U_integral_one ha (Real.sqrt_nonneg _), Real.sq_sqrt hx,
    ← integral_sub (integrableOn_U ha one_pos hT) (integrableOn_U ha one_pos ht),
    moment,← integral_const_mul]
  apply integral_mono_ae ((integrableOn_moment ha one_pos 1).const_mul _)
    ((integrableOn_U ha one_pos hT).sub (integrableOn_U ha one_pos ht))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  simp only [Pi.sub_apply,pow_one,← mul_assoc,← sub_mul]
  exact mul_le_mul_of_nonneg_right (h (s z) (s_pos hz) (s_lt_one hz)) (lambdaDensity_pos a one_pos hz).le

lemma threshold_difference (ha : 0 ≤ a) (hk : 0 < kappa K α) (hx : 0 ≤ x) {m : ℝ}
    (h : ∀ c : ℝ, 0 < c → c < 1 → m*c ≤ U c (cutoff K α) - U c (beta*x)) :
    m * delta a (cutoff K α) ≤ 1 - threshold a K α * F a (√x) := by
  have ht := cutoff_pos hk
  have hp : 0 < F a (R (cutoff K α)) := F_pos (R_pos ht)
  have he := F_difference ha hx ht.le h
  rw [delta,threshold,← mul_div_assoc,div_mul_eq_mul_div,one_mul,one_sub_div hp.ne',
    div_le_div_iff_of_pos_right hp]
  exact he

lemma positive_buffer (ha : 0 ≤ a) (hT : 9 ≤ T) :
    (1-v) * delta a T ≤ 1 - (1 / F a (R T)) / b₁ a := by
  have hT' : 0 < T := by linarith
  have hp : 0 < F a (R T) := F_pos (R_pos hT')
  have h₀ : moment a 1 0 ≤ F a (R T) := by
    have h : R 1 ≤ R T := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) beta_pos.le)
    rw [moment_zero_eq ha one_pos]
    exact (F_strictMonoOn a).monotoneOn (R_pos one_pos).le (R_pos hT').le h
  have hi : (b₁ a)⁻¹ ≤ moment a 1 0 - (1 - v) * moment a 1 1 := by
    rw [b₁_eq_moments ha,inv_inv]
    linarith only [moment_succ_lt ha one_pos 1,moment_succ_lt ha one_pos 2,
      moment_succ_lt ha one_pos 3,moment_succ_lt ha one_pos 4]
  rw [delta,← mul_div_assoc, div_eq_mul_inv _ (b₁ a), div_mul_eq_mul_div, one_mul,
    one_sub_div hp.ne', div_le_div_iff_of_pos_right hp]
  linarith

theorem buffer (ha : 0 ≤ a) (hk : 0 < kappa K α) (hb : b ≤ threshold a K α) :
    delta a (cutoff K α) / 2 ≤ 1 - b / b₁ a := by
  have hv : v ≤ 1/2 := by
    rw [v,div_le_iff₀ (by positivity)]
    linarith [beta_bounds.2,Real.pi_gt_three]
  refine le_trans ?_ (sub_le_sub_left (div_le_div_of_nonneg_right hb (b₁_pos ha).le) _)
  refine le_trans ?_ (positive_buffer ha (cutoff_ge hk))
  nlinarith [delta_pos ha (cutoff_pos hk)]

theorem threshold_lt_b₁ (ha : 0 ≤ a) (hk : 0 < kappa K α) : threshold a K α < b₁ a := by
  have h := (half_pos (delta_pos ha (cutoff_pos hk))).trans_le (buffer ha hk le_rfl)
  exact (div_lt_one (b₁_pos ha)).mp (sub_pos.mp h)

private lemma exp_27 : 1 < 0.03 * (1 / 10^9) * Real.exp 27 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    ((by norm_num : (2.7 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le) 27
  rw [Real.exp_one_pow] at he
  norm_num at he
  linarith

lemma tail_comparison (hk : 0 < kappa K α) (ht : cutoff K α ≤ t) :
    (t - cutoff K α) * Real.exp (-baseRate*t) <
      0.03 * (1 / 10^9) * kappa K α * Real.exp (-slow*t) := by
  have ht₀ := (cutoff_pos hk).trans_le ht
  have he : Real.exp (3*t) = Real.exp 27 * (1 / kappa K α) * Real.exp (3*(t-cutoff K α)) := by
    rw [← Real.exp_log (one_div_pos.mpr hk),← Real.exp_add,← Real.exp_add]
    congr 1
    unfold cutoff
    ring
  have hl : t - cutoff K α < Real.exp (3*(t-cutoff K α)) := by
    linarith [Real.add_one_le_exp (3*(t-cutoff K α))]
  have hh : t - cutoff K α < 0.03 * (1 / 10^9) * kappa K α * Real.exp (3*t) := by
    rw [he, show 0.03 * (1 / 10^9) * kappa K α *
      (Real.exp 27 * (1 / kappa K α) * Real.exp (3*(t-cutoff K α))) =
      (0.03 * (1 / 10^9) * Real.exp 27) * Real.exp (3*(t-cutoff K α)) by field_simp]
    exact hl.trans (lt_mul_of_one_lt_left (Real.exp_pos _) exp_27)
  refine (mul_lt_mul_of_pos_right hh (Real.exp_pos _)).trans_le ?_
  rw [mul_assoc _ (Real.exp (3*t)),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right slow_gap.le ht₀.le]

private lemma middle_nonneg (hk : 0 < kappa K α) (_hx : 0 ≤ x) (ht : beta*x ≤ cutoff K α) :
    0 ≤ 1 - threshold a K α * F a (√x) := by
  have hr := R_pos (cutoff_pos hk)
  have he : √x ≤ R (cutoff K α) := Real.sqrt_le_sqrt ((le_div_iff₀ beta_pos).mpr
    (by rw [mul_comm]; exact ht))
  rw [threshold,one_div,← div_eq_inv_mul,sub_nonneg,div_le_one (F_pos hr)]
  exact (F_strictMonoOn a).monotoneOn (Real.sqrt_nonneg _) hr.le he

private lemma endpoint_positive (ha : 0 ≤ a) (hk : 0 < kappa K α) (hx : 0 ≤ x) :
    0 < w a (threshold a K α) x + tau a K α * correction.f x := by
  have hd := delta_pos ha (cutoff_pos hk)
  have hp := tau_pos ha hk
  have hg := G_pos 1 x
  rcases le_total (beta*x) 6 with ht|ht
  · have hw := threshold_difference ha hk hx
      (fun _ hc hc' => U_low hc hc' (mul_nonneg beta_pos.le hx) ht (cutoff_ge hk))
    have he : tau a K α ≤ (1 / 10^9) * delta a (cutoff K α) :=
      mul_le_of_le_one_right (by positivity) (kappa_le K α)
    unfold w
    refine lt_of_lt_of_le ?_ (add_le_add (mul_le_mul_of_nonneg_right hw hg.le)
      (mul_le_mul_of_nonneg_left (correction_low hx ht) hp.le))
    linarith only [mul_le_mul_of_nonneg_right he hg.le, mul_pos hd hg]
  have hh := correction_high hx ht
  rcases le_total (beta*x) (cutoff K α) with hu|hu
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (middle_nonneg hk hx hu) hg.le)
      (mul_pos hp (lt_of_lt_of_le (by positivity) hh))
  · have hw := threshold_difference ha hk hx
      (fun _ hc hc' => U_tail hc hc' (cutoff_ge hk) hu)
    unfold w
    refine lt_of_lt_of_le ?_ (add_le_add (mul_le_mul_of_nonneg_right hw hg.le)
      (mul_le_mul_of_nonneg_left hh hp.le))
    rw [G_one_base,tau]
    linarith only [mul_lt_mul_of_pos_left (tail_comparison hk hu) hd]

/-- Strict positivity for all radii, including the region where w is negative. -/
theorem corrected_weight_pos (ha : 0 ≤ a) (hk : 0 < kappa K α)
    (hb : b ≤ threshold a K α) (hx : 0 ≤ x) :
    0 < w a b x + tau a K α * correction.f x := by
  refine (endpoint_positive ha hk hx).trans_le (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hb (F_nonneg (Real.sqrt_nonneg _))) _)
    (G_pos _ _).le

end Vortex.Attractive
end
