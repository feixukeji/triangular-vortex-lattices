import Vortex.Variation
import ExactEnergy.LargeCell

/-!
# The absolute error for the dipolar multiplier on expanding cells

Taking the Gaussian difference before bounding the Poisson error is important.
At zero thickness only the difference has an integrable majorant near zero.
-/
noncomputable section
open SQ SQ.Torus MeasureTheory Set Filter TriangularVortexLattices.ExactEnergy
open scoped Real Topology
namespace Vortex
set_option maxHeartbeats 500000

private def widthTerm (a σ x t : ℝ) : ℝ :=
  (G σ x - G (σ + t / π) x) * nuDensity a t

private theorem widthTerm_eq (a σ : ℝ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    widthTerm a σ x t = (1 - Real.exp (-t * Real.sqrt x ^ 2)) * nuDensity a t * G σ x := by
  have he : G (σ + t / π) x = Real.exp (-t * x) * G σ x := by
    rw [G,G,← Real.exp_add]
    congr 1
    have hp := Real.pi_pos
    field_simp
    ring
  rw [widthTerm, Real.sq_sqrt hx,he]
  ring

private def widthSum (T : Torus) (a σ t : ℝ) : ℝ :=
  (theta T (G σ) - theta T (G (σ + t / π))) * nuDensity a t

theorem theta_FG_integral (T : Torus) {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    theta T (fun x => F a (Real.sqrt x) * G σ x) =
    ∫ t in Ioi (0 : ℝ), (theta T (G σ) - theta T (G (σ + t / π))) * nuDensity a t := by
  have hi (k : Label) : IntegrableOn (widthTerm a σ (sk T k)) (Ioi 0) := by
    rw [funext (widthTerm_eq a σ (sk_nonneg T k))]
    exact (integrableOn_diff ha (Real.sqrt_nonneg _)).mul_const _
  have he (k : Label) : (∫ t in Ioi (0 : ℝ), widthTerm a σ (sk T k) t) =
      F a (Real.sqrt (sk T k)) * G σ (sk T k) := by
    simp_rw [widthTerm_eq a σ (sk_nonneg T k), integral_mul_const,
      ← F_eq_integral_diff ha (Real.sqrt_nonneg _)]
  have hs : Summable (fun k => ∫ t in Ioi (0 : ℝ), ‖widthTerm a σ (sk T k) t‖) := by
    refine (summable_FG T ha hσ).congr fun k => ?_
    rw [← he]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => (Real.norm_of_nonneg ?_).symm
    change 0 < t at ht
    exact mul_nonneg (sub_nonneg.mpr (G_anti (sk_nonneg T k)
      (le_add_of_nonneg_right (by positivity)))) (by unfold nuDensity; positivity)
  have h := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [he] at h
  rw [theta,h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  change 0 < t at ht
  have ht' : 0 < σ + t / π := by positivity
  simp only [widthTerm, theta, tsum_mul_right, (summable_G T hσ).tsum_sub (summable_G T ht')]

private theorem widthSum_integrable (T : Torus) {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    IntegrableOn (widthSum T a σ) (Ioi 0) := by
  by_contra hn
  have hp : 0 < theta T (fun x => F a (Real.sqrt x) * G σ x) := by
    apply (summable_FG T ha hσ).tsum_pos (i := ![1,0])
    · exact fun k => mul_nonneg (F_nonneg (Real.sqrt_nonneg _)) (G_pos _ _).le
    · have hk : (![1,0] : Label) ≠ 0 := by
        intro h
        have hh := congrFun h 0
        simp at hh
      exact mul_pos (F_pos (Real.sqrt_pos.mpr (sk_pos T hk))) (G_pos _ _)
  rw [theta_FG_integral T ha hσ] at hp
  change 0 < ∫ t in Ioi (0 : ℝ), widthSum T a σ t at hp
  rw [integral_undef hn] at hp
  exact lt_irrefl _ hp

def errorMix (S : Torus) (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (scaledTheta S n (G 2) - scaledTheta S n (G (2 + t / π))) * nuDensity a t -
    (n : ℝ)^2 / 2 * collapseKernel a t

lemma errorMix_identity (S : Torus) (hS : S.N = 1) {a : ℝ} (ha : 0 ≤ a)
    {n : ℕ} (hn : 0 < n) :
    IntegrableOn (errorMix S a n) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), errorMix S a n t) =
      scaledTheta S n (fun x => F a (Real.sqrt x) * G 2 x) -
        (n : ℝ)^2 / 2 * collapseIntegral a := by
  let T := largeCell hS n hn
  have hi := widthSum_integrable T ha (by norm_num : (0:ℝ) < 2)
  have hj := (collapseKernel_integrable a).const_mul ((n : ℝ)^2 / 2)
  have hf : errorMix S a n = fun t => widthSum T a 2 t - (n : ℝ)^2 / 2 * collapseKernel a t := by
    funext t
    simp only [errorMix, widthSum, T, largeCell_theta]
  rw [hf]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj, integral_const_mul, ← largeCell_theta hS hn,
    theta_FG_integral _ ha (by norm_num)]
  rfl

lemma errorMix_eq (S : Torus) (hS : S.N = 1) (a : ℝ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) :
    errorMix S a n t =
      (gaussianError S ((n : ℝ)^2 / 2) -
        gaussianError S ((n : ℝ)^2 / (2 + t / π))) * nuDensity a t := by
  have he : (n : ℝ)^2 / (2 + t / π) = (1 - t / (2 * π + t)) * ((n : ℝ)^2 / 2) := by
    have hp := Real.pi_pos
    field_simp
    ring
  rw [← scaledTheta_error S hS hn (by norm_num : (0:ℝ) < 2),
    ← scaledTheta_error S hS hn (show 0 < 2 + t / π by positivity), he, errorMix, collapseKernel]
  ring

/-- The absolute error in the ideal dipole sum tends to zero, also for a = 0. -/
theorem scaledFG_residual (S : Torus) (hS : S.N = 1) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => scaledTheta S n (fun x => F a (Real.sqrt x) * G 2 x) -
        (n : ℝ)^2 / 2 * collapseIntegral a) atTop (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := gaussianError_bounded S hS
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (errorMix S a n)
      (volume.restrict (Ioi 0)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (errorMix_identity S hS ha hn).1.aestronglyMeasurable
  have hbound : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Ioi 0),
      ‖errorMix S a n t‖ ≤ 8 * C * collapseKernel a t := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have he : (n : ℝ)^2 / (2 + t / π) = (1 - t / (2 * π + t)) * ((n : ℝ)^2 / 2) := by
      have hp := Real.pi_pos
      field_simp
      ring
    have hν : 0 ≤ nuDensity a t := by unfold nuDensity; positivity
    rw [errorMix_eq S hS a hn ht, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hν,
      collapseKernel, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (gaussianError_variation S hC hB
      (by positivity) (by positivity) (by positivity) he) hν
  have hlim : ∀ᵐ t ∂volume.restrict (Ioi 0), Tendsto (fun n => errorMix S a n t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have H := gaussianError_tendsto S
    have h := ((H.comp (scale_tendsto (by norm_num : (0:ℝ) < 2))).sub
      (H.comp (scale_tendsto (show 0 < 2 + t / π by positivity)))).mul_const (nuDensity a t)
    rw [sub_self,zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (errorMix_eq S hS a hn ht).symm
  have h := tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun t => 8 * C * collapseKernel a t) hmeas hbound
    ((collapseKernel_integrable a).const_mul _) hlim
  rw [integral_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (errorMix_identity S hS ha hn).2

end Vortex
