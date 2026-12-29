import ExactEnergy.Mixture

/-!
# The long-rectangle threshold

A primitive in the Gaussian mixture variable works across the exceptional
thickness a = √π. Its regularized expression is also continuous at a = u = 0.
-/

noncomputable section
open MeasureTheory Set Filter Topology Real
open TriangularVortexLattices.ExactEnergy
namespace Vortex.Rectangle

def kernel (a u : ℝ) := (1 - √π / √(π + u)) * nuDensity a u

theorem kernel_pos (a : ℝ) {u : ℝ} (hu : 0 < u) : 0 < kernel a u := by
  have h : √π < √(π + u) := sqrt_lt_sqrt pi_pos.le (by linarith)
  exact mul_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr h)) (by unfold nuDensity; positivity)

theorem kernel_lt (a : ℝ) {u : ℝ} (hu : 0 < u) : kernel a u < collapseKernel a u := by
  unfold kernel collapseKernel
  apply mul_lt_mul_of_pos_right _ (by unfold nuDensity; positivity)
  have hp : 0 < √π := by positivity
  have h : √π < √(π + u) := sqrt_lt_sqrt pi_pos.le (by linarith)
  have hs : 2*√π*√(π + u) < 2*π + u := by
    nlinarith [sq_sqrt pi_pos.le, sq_sqrt (show 0 ≤ π + u by positivity),
      sq_pos_of_pos (sub_pos.mpr h)]
  field_simp
  nlinarith [mul_lt_mul_of_pos_left hs hp, sq_sqrt pi_pos.le,
    congrArg (fun x => x * √(π+u)) (sq_sqrt pi_pos.le)]

theorem kernel_integrable (a : ℝ) : IntegrableOn (kernel a) (Ioi (0:ℝ)) := by
  refine (collapseKernel_integrable a).mono' ?_ ?_
  · unfold kernel nuDensity
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with u hu
    rw [Real.norm_of_nonneg (kernel_pos a hu).le]
    exact (kernel_lt a hu).le

private def regular (a u : ℝ) :=
  -(1 + (√(a^2+u) - a^2/√(a^2+u)) / (√(π+u) + √π)) /
    (√π * (√(a^2+u) + √(π+u)))

private def primitive (a u : ℝ) :=
  -1 / (√π * √(a^2+u)) + 1 / (√(a^2+u) * (√(a^2+u) + √(π+u)))

private theorem regular_eq (a : ℝ) {u : ℝ} (hu : 0 < u) : regular a u = primitive a u := by
  unfold regular primitive
  field_simp
  nlinarith only [sq_sqrt (show 0 ≤ a^2+u by positivity),
    sq_sqrt (show 0 ≤ π+u by positivity), sq_sqrt pi_pos.le]

private theorem regular_zero {a : ℝ} (ha : 0 ≤ a) :
    regular a 0 = -1 / (π + √π*a) := by
  have he : a^2/a = a := by
    rcases ha.eq_or_lt with h|h
    · simp [← h]
    · field_simp
  simp only [regular, add_zero, sqrt_sq ha, he, sub_self, zero_div]
  rw [mul_add, Real.mul_self_sqrt pi_pos.le, add_comm]

private theorem regular_cont (a : ℝ) : ContinuousAt (regular a) 0 := by
  have h : ContinuousAt (fun u : ℝ => a^2 / √(a^2+u)) 0 := by
    by_cases ha : a = 0
    · simp [ha, continuousAt_const]
    · have hp : 0 < a^2 := sq_pos_of_ne_zero ha
      exact continuousAt_const.div (by fun_prop) (by dsimp; positivity)
  have hs : ContinuousAt (fun u : ℝ => √(a^2+u)) 0 := by fun_prop
  have hb : ContinuousAt (fun u : ℝ => √(π+u)) 0 := by fun_prop
  have hr := (hs.sub h).div (hb.add (continuousAt_const (y := √π)))
    (show √(π+0) + √π ≠ 0 by positivity)
  exact ((continuousAt_const (y := 1)).add hr).neg.div
    ((continuousAt_const (y := √π)).mul (hs.add hb))
    (show √π * (√(a^2+0) + √(π+0)) ≠ 0 by positivity)

private theorem regular_deriv (a : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (regular a) (kernel a u) u := by
  have ha : 0 < a^2+u := by positivity
  have hp : 0 < π+u := by positivity
  have hA := ((hasDerivAt_id' u).const_add (a^2)).sqrt ha.ne'
  have hB := ((hasDerivAt_id' u).const_add π).sqrt hp.ne'
  have hd : HasDerivAt (primitive a) (kernel a u) u := by
    apply ((HasDerivAt.div (hasDerivAt_const u (-1)) (hA.const_mul √π)
      (by dsimp; positivity)).add ((hasDerivAt_const u 1).div (hA.mul (hA.add hB))
      (by dsimp; positivity))).congr_deriv
    unfold kernel nuDensity
    simp only [Pi.add_apply, Pi.mul_apply]
    field_simp
    ring
  exact hd.congr_of_eventuallyEq (eventually_gt_nhds hu |>.mono fun _ hx => regular_eq a hx)

private theorem regular_limit (a : ℝ) : Tendsto (regular a) atTop (𝓝 0) := by
  have ha : Tendsto (fun u : ℝ => √(a^2+u)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hb : Tendsto (fun u : ℝ => √(π+u)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h := (tendsto_const_nhds (x := (-1:ℝ))).div_atTop (ha.const_mul_atTop (by positivity : 0 < √π))
  have h' := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (ha.atTop_mul_atTop₀ (ha.atTop_add_atTop hb))
  have hP : Tendsto (primitive a) atTop (𝓝 0) := by
    have hsum := h.add h'
    rw [add_zero] at hsum
    exact hsum
  refine Tendsto.congr' ?_ hP
  filter_upwards [eventually_gt_atTop 0] with u hu using (regular_eq a hu).symm

theorem kernel_integral {a : ℝ} (ha : 0 ≤ a) :
    (∫ u in Ioi (0:ℝ), kernel a u) = 1 / (π + √π*a) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (regular_cont a).continuousWithinAt
    (fun _ hu => regular_deriv a hu) (kernel_integrable a) (regular_limit a), regular_zero ha]
  ring

theorem collapse_lt_rectangle {a : ℝ} (ha : 0 ≤ a) : collapseThreshold a < π + √π*a := by
  let f := fun u => collapseKernel a u - kernel a u
  have hf (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : 0 < f u := sub_pos.mpr (kernel_lt a hu)
  have hp : 0 < ∫ u in Ioi (0:ℝ), f u := by
    have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using (hf u hu).le
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn
      ((collapseKernel_integrable a).sub (kernel_integrable a))).2
    rw [inter_eq_self_of_subset_right (show Ioi (0:ℝ) ⊆ Function.support f from
      fun u hu => (hf u hu).ne')]
    simp
  unfold f at hp
  rw [integral_sub (collapseKernel_integrable a) (kernel_integrable a),
    kernel_integral ha, sub_pos] at hp
  rw [collapseThreshold, ← one_div, div_lt_iff₀ (collapseIntegral_pos _)]
  rw [div_lt_iff₀ (by positivity)] at hp
  exact hp.trans_eq (mul_comm _ _)

end Vortex.Rectangle
