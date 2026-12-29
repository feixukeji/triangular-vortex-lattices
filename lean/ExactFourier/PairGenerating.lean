import ExactFourier.PairMass
import ExactEnergy.Gaussian

/-! # The generating function for the nonnegative relative angular masses -/

open SQ SQ.Torus MeasureTheory Set TriangularVortexLattices.ExactEnergy
open scoped Real ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 750000

variable {T : Torus}

private def boxMeasure := (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))

private instance : IsFiniteMeasure boxMeasure := by unfold boxMeasure; infer_instance

private def boxPoint (T : Torus) (x : ℝ × ℝ) := (x.1 : ℂ) * T.ω 0 + (x.2 : ℂ) * T.ω 1

private lemma boxPoint_continuous (T : Torus) : Continuous (boxPoint T) := by
  unfold boxPoint
  fun_prop

private lemma cellAvg_box (T : Torus) {F : ℂ → ℝ} (h : Continuous F) :
    cellAvg T.ω F = ∫ x, F (boxPoint T x) ∂boxMeasure := by
  have hi : Integrable (fun x => F (boxPoint T x)) boxMeasure := by
    unfold boxMeasure
    rw [Measure.prod_restrict]
    exact ((h.comp (boxPoint_continuous T)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold boxMeasure at hi ⊢
  rw [integral_prod _ hi]
  simp only [cellAvg, boxPoint, intervalIntegral.integral_of_le zero_le_one]

private lemma cell_pair_gaussian (u : State T) {c t : ℝ} (ht : 0 < t)
    (hc : 0 < c) (he : c + π / 2 = π / (2 * t)) :
    HasSum (fun j => 2 * t * (relativeMass u j * t ^ j))
      (∫ y : ℂ, correlation u.u y * Real.exp (-c * ‖y‖ ^ 2)) := by
  have huc := continuous_fn u.u
  obtain ⟨M,hM⟩ := bounded_fn u.u
  let f (x : ℝ × ℝ) (y : ℂ) :=
    pairDensity u.u.fn (boxPoint T x) y * Real.exp (-c * ‖y‖ ^ 2)
  have hfi : Integrable (Function.uncurry f) (boxMeasure.prod (volume : Measure ℂ)) := by
    refine (((integrable_gaussian_complex hc).const_mul (M ^ 4)).comp_snd boxMeasure).mono' ?_ ?_
    · simp only [f, boxPoint, pairDensity]
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards with q
      change ‖pairDensity u.u.fn (boxPoint T q.1) q.2 * Real.exp (-c * ‖q.2‖ ^ 2)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold pairDensity; positivity)]
      exact mul_le_mul_of_nonneg_right (pairDensity_le hM _ _) (Real.exp_pos _).le
  let F (j : ℕ) (x : ℝ × ℝ) :=
    2 * t * ((j.factorial : ℝ) * (1 / (2 * π)) ^ j * relativeWeight u j (boxPoint T x) * t ^ j)
  have hm (j : ℕ) : AEStronglyMeasurable (F j) boxMeasure := by
    have hh := (relativeWeight_continuous u j).comp (boxPoint_continuous T)
    exact (continuous_const.mul ((continuous_const.mul hh).mul continuous_const)).aestronglyMeasurable
  have hn (j : ℕ) (x : ℝ × ℝ) : 0 ≤ F j x := by
    have := relativeWeight_nonneg u j (boxPoint T x)
    unfold F
    positivity
  have hs := hasSum_integral_nonnegative hfi.integral_prod_left hm hn
    (fun x => pair_gaussian_series u (boxPoint T x) ht hc he)
  have heq (y : ℂ) : (∫ x, f x y ∂boxMeasure) =
      correlation u.u y * Real.exp (-c * ‖y‖ ^ 2) := by
    unfold f correlation
    rw [integral_mul_const, cellAvg_box T (F := fun z => pairDensity u.u.fn z y)
      (by unfold pairDensity; fun_prop)]
  simp only [Function.uncurry_apply_pair] at hs
  rw [integral_integral_swap hfi] at hs
  simp_rw [heq] at hs
  apply hs.congr_fun
  intro j
  unfold F relativeMass
  rw [integral_const_mul, integral_mul_const, integral_const_mul, cellAvg_box T
    (relativeWeight_continuous u j)]

/-- The nonnegative angular coefficients have exactly the Gaussian generating
function from the spectral side, on the entire interval `0 < t < 1`. -/
theorem hasSum_relativeMass (u : State T) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    HasSum (fun j => relativeMass u j * t ^ j)
      ((1 - t)⁻¹ * spectrum u (G ((1 + t) / (1 - t)))) := by
  let s := 2 * t / (1 - t)
  have hp : 0 < 1 - t := sub_pos.mpr ht'
  have hs : 0 < s := div_pos (by positivity) hp
  have hc : 0 < π / s := div_pos Real.pi_pos hs
  have he : π / s + π / 2 = π / (2 * t) := by unfold s; field_simp; ring
  have h := cell_pair_gaussian u ht hc he
  rw [integral_correlation u hs, show s + 1 = (1 + t) / (1 - t) by
    unfold s; field_simp; ring] at h
  have hne : 2 * t ≠ 0 := by positivity
  have hf := h.mul_left (2 * t)⁻¹
  rw [← mul_assoc, show (2 * t)⁻¹ * s = (1 - t)⁻¹ by unfold s; field_simp] at hf
  exact hf.congr_fun (fun j => (inv_mul_cancel_left₀ hne _).symm)

end
end Vortex
