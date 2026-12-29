import ExactIntegration.Moments
import ExactCertificates.Stability
import ExactCertificates.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The interpolation band in the attractive correction

Use the geometric Fourier kernel on [-1,1]. Its nonnegative integer
coefficients are exactly the values of exp(-5πt/2). The recurrence for
the negative coefficients and a uniform norm bound give the normalization
without a pointwise Fourier inversion assumption.
-/

open SQ MeasureTheory Set Filter Topology
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates
open scoped Real ComplexConjugate
noncomputable section
namespace Vortex.Attractive

def clip (y : ℝ) := max (-1) (min 1 y)

theorem clip_le (y : ℝ) : |clip y| ≤ 1 := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

def osc (t y : ℝ) : ℂ := Complex.exp (↑(π * t * clip y) * Complex.I)

lemma osc_continuous (t : ℝ) : Continuous (osc t) := by unfold osc clip; fun_prop

lemma norm_osc (t y : ℝ) : ‖osc t y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma osc_add (t u y : ℝ) : osc (t + u) y = osc t y * osc u y := by
  unfold osc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma osc_sub (t u y : ℝ) : osc (t-u) y = osc t y * conj (osc u y) := by
  unfold osc
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

lemma norm_osc_sub (t u y : ℝ) : ‖osc t y - osc u y‖ ≤ π * |t-u| := by
  have he : osc t y - osc u y = (osc (t-u) y - 1) * osc u y := by
    rw [sub_mul, one_mul, ← osc_add, sub_add_cancel]
  rw [he,norm_mul,norm_osc,mul_one,osc,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_of_le_one_right (by positivity) (clip_le y)

abbrev bandMeasure : Measure ℝ := volume.restrict (Ioc (-1) 1)

lemma bandMeasure_real : bandMeasure.real univ = 2 := by
  simp [bandMeasure, Measure.real, Real.volume_Ioc]
  norm_num

lemma osc_integral (n : ℤ) :
    (∫ y, osc n y ∂bandMeasure) = if n = 0 then 2 else 0 := by
  by_cases hn : n = 0
  · subst n
    norm_num [osc, integral_const]
  rw [ite_eq_right hn]
  let c := (π : ℂ) * n * Complex.I
  have hc : c ≠ 0 := by
    have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero hp (Int.cast_ne_zero.mpr hn)) Complex.I_ne_zero
  have he : (∫ y, osc n y ∂bandMeasure) = ∫ y in (-1 : ℝ)..1, Complex.exp (c*y) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hy' : clip y = y := by rw [clip,min_eq_right hy.2,max_eq_right hy.1.le]
    rw [osc,hy']
    congr 1
    unfold c
    push_cast
    ring
  rw [he,integral_exp_mul_complex hc, sub_eq_zero.mpr _,zero_div]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨n,?_⟩
  unfold c
  push_cast
  ring

def target (t : ℝ) := Real.exp (-(π * (5/2))*t)

lemma target_one_bound : target 1 ≤ 1 / 1001 := by
  have h : 1001 ≤ Real.exp 7 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283)
      Real.exp_one_gt_d9.le 7
    rw [Real.exp_one_pow] at ht
    norm_num at ht
    linarith
  rw [target,mul_one,Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (h.trans (Real.exp_le_exp.mpr
    (by linarith [Real.pi_gt_three])))

def bandWeight (y : ℝ) := (1 / 2 : ℂ) / (1 - ↑(target 1) * osc (-1) y)

lemma denom_bound (y : ℝ) : 1000 / 1001 ≤ ‖1 - (target 1 : ℂ) * osc (-1) y‖ := by
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_one,norm_mul,norm_osc,mul_one,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ target 1 from (Real.exp_pos _).le)]
  linarith [target_one_bound]

lemma norm_bandWeight (y : ℝ) : ‖bandWeight y‖ ≤ 1.001 / 2 := by
  rw [bandWeight,norm_div,norm_div,norm_one,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (denom_bound y)).trans ?_
  norm_num

lemma measurable_weight : Measurable bandWeight := by
  have ho := (osc_continuous (-1)).measurable
  unfold bandWeight
  fun_prop

lemma weight_integrable : Integrable bandWeight bandMeasure :=
  (integrable_const (1.001 / 2 : ℝ)).mono' measurable_weight.aestronglyMeasurable
    (Eventually.of_forall norm_bandWeight)

lemma mass_weight : (∫ y, ‖bandWeight y‖ ∂bandMeasure) ≤ 1.001 := by
  have h := integral_mono weight_integrable.norm (integrable_const _)
    (show (fun y => ‖bandWeight y‖) ≤ (fun _ => 1.001 / 2) from norm_bandWeight)
  rw [integral_const,bandMeasure_real, smul_eq_mul] at h
  linarith

def P (t : ℝ) : ℂ := ∫ y, bandWeight y * osc t y ∂bandMeasure

lemma kernel_integrable (t : ℝ) :
    Integrable (fun y => bandWeight y * osc t y) bandMeasure :=
  weight_integrable.norm.mono'
    (measurable_weight.mul (osc_continuous t).measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => by simp [norm_osc])

lemma norm_P_le (t : ℝ) : ‖P t‖ ≤ 1.001 := by
  refine le_trans (norm_integral_le_of_norm_le weight_integrable.norm ?_) mass_weight
  filter_upwards with y
  simp [norm_osc]

private lemma P_rec (n : ℤ) :
    P n - (target 1 : ℂ) * P (n - 1 : ℤ) = if n = 0 then 1 else 0 := by
  have he : P n - (target 1 : ℂ) * P (n - 1 : ℤ) =
      (1/2 : ℂ) * ∫ y, osc n y ∂bandMeasure := by
    rw [P,P,← integral_const_mul,← integral_sub (kernel_integrable _) ((kernel_integrable _).const_mul _),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hne : 1 - (target 1 : ℂ) * osc (-1) y ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (denom_bound y))
    dsimp only
    rw [Int.cast_sub,Int.cast_one,sub_eq_add_neg (n:ℝ),osc_add,bandWeight]
    field_simp
  rw [he, osc_integral]
  split <;> norm_num

lemma P_neg_one : P (-1) = 0 := by
  have he (m : ℕ) : P (-1) = (↑(target 1) : ℂ)^m * P (-1 - (m:ℤ) : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := P_rec (-1 - (m:ℤ))
      rw [ite_eq_right (show -1 - (m:ℤ) ≠ 0 by omega), sub_eq_zero] at h
      rw [ih,h,pow_succ,mul_assoc,Int.natCast_succ,← sub_sub]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ target 1 from (Real.exp_pos _).le) (target_one_bound.trans_lt (by norm_num))).mul_const
    (1.001 : ℝ)
  rw [← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  rw [zero_mul] at hlim
  apply ge_of_tendsto hlim
  filter_upwards with m
  rw [he m,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ target 1 from (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (norm_P_le _) (pow_nonneg (Real.exp_pos _).le _)

/-- Exact interpolation at every nonnegative integral shell. -/
theorem P_integer (n : ℤ) (hn : 0 ≤ n) : P n = (target n : ℂ) := by
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hn
  induction m with
  | zero =>
    have he := P_rec 0
    simpa [target, P_neg_one] using he
  | succ m ih =>
    have he := P_rec ((m+1 : ℕ) : ℤ)
    rw [ite_eq_right (by omega), sub_eq_zero, Int.natCast_succ, add_sub_cancel_right] at he
    rw [Int.natCast_succ, he, ih (by omega), ← Complex.ofReal_mul]
    unfold target
    rw [← Real.exp_add]
    congr 2
    push_cast
    ring

lemma norm_P_sub (t u : ℝ) : ‖P t - P u‖ ≤ 1.001 * (π * |t-u|) := by
  rw [P,P,← integral_sub (kernel_integrable _) (kernel_integrable _)]
  refine le_trans (norm_integral_le_of_norm_le
    (weight_integrable.norm.mul_const (π * |t-u|)) ?_) ?_
  · filter_upwards with y
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_osc_sub t u y) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right mass_weight (by positivity)

private lemma target_diff {u t : ℝ} (hu : 0 ≤ u) (h : u ≤ t) :
    |target t - target u| ≤ π * (5/2) * |t-u| := by
  have hp : 0 < π * (5/2) := by positivity
  have hu' : target u ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hu)
  have ht : target t ≤ target u := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hp.le))
  rw [abs_of_nonpos (sub_nonpos.mpr ht), abs_of_nonneg (sub_nonneg.mpr h)]
  have he : target t = target u * Real.exp (-(π * (5/2)) * (t - u)) := by
    rw [target,target, ← Real.exp_add]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(π * (5/2)) * (t-u)))
    (show 0 ≤ target u from (Real.exp_pos _).le)
  rw [← he] at hh
  linarith [mul_le_mul_of_nonneg_right hu' (mul_nonneg hp.le (sub_nonneg.mpr h))]

lemma target_bound {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    |target t - target u| ≤ π * (5/2) * |t-u| := by
  rcases le_total u t with h|h
  · exact target_diff hu h
  · rw [abs_sub_comm,abs_sub_comm t]
    exact target_diff ht h

lemma interpolation_gap {t : ℝ} (ht : 0 ≤ t) :
    ‖(target t : ℂ) - P t‖^2 ≤ 125 * (integerDist nodes t)^2 := by
  obtain ⟨n,hn,hd,_⟩ := nearest_node ht
  have hn₀ : (0 : ℝ) ≤ n := by exact_mod_cast hn.1.le
  have he : (target t : ℂ) - P t = (↑(target t - target n) : ℂ) - (P t - P n) := by
    rw [P_integer n hn.1.le,Complex.ofReal_sub]
    ring
  have h : ‖(target t : ℂ) - P t‖ ≤ 11.1 * |t - n| := by
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine (add_le_add (target_bound hn₀ ht) (norm_P_sub t n)).trans ?_
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (abs_nonneg _)
  rw [hd]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end Vortex.Attractive
end
