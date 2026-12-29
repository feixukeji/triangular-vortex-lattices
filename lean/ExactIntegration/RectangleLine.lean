import ExactIntegration.RectangleKernel

/-!
# Identification of the rectangle threshold with a one-dimensional integral

Compute the Gaussian mixture by Tonelli, using the collapse kernel as
a majorant that is integrable even at thickness zero.
-/

noncomputable section
open MeasureTheory Set Filter Topology Real
open TriangularVortexLattices.ExactEnergy
namespace Vortex.Rectangle

private def lineKernel (a u x : ℝ) :=
  (exp (-π * x^2) - exp (-(π+u) * x^2)) * nuDensity a u

private theorem lineKernel_nonneg (a : ℝ) {u : ℝ} (hu : 0 < u) (x : ℝ) :
    0 ≤ lineKernel a u x := by
  have h : 0 ≤ exp (-π * x^2) - exp (-(π+u) * x^2) :=
    sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
  exact mul_nonneg h (by unfold nuDensity; positivity)

private theorem lineKernel_integral (a : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ x : ℝ, lineKernel a u x) = kernel a u := by
  unfold lineKernel kernel
  rw [integral_mul_const, integral_sub (integrable_exp_neg_mul_sq pi_pos)
    (integrable_exp_neg_mul_sq (show 0 < π+u by positivity)), integral_gaussian, integral_gaussian,
    div_self pi_ne_zero, sqrt_one, sqrt_div pi_pos.le]

set_option maxHeartbeats 600000 in
private theorem lineKernel_integrable (a : ℝ) :
    Integrable (Function.uncurry (lineKernel a))
      ((volume.restrict (Ioi 0)).prod (volume : Measure ℝ)) := by
  have hm : Measurable (Function.uncurry (lineKernel a)) := by
    unfold Function.uncurry lineKernel nuDensity
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    change Integrable (lineKernel a u)
    unfold lineKernel
    exact ((integrable_exp_neg_mul_sq pi_pos).sub
      (integrable_exp_neg_mul_sq (show 0 < π+u by positivity))).mul_const (nuDensity a u)
  · refine (kernel_integrable a).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change kernel a u = ∫ x : ℝ, ‖lineKernel a u x‖
    simp_rw [Real.norm_of_nonneg (lineKernel_nonneg a hu _)]
    exact (lineKernel_integral a hu).symm

theorem line_integral_F {a : ℝ} (ha : 0 ≤ a) :
    (∫ x : ℝ, F a |x| * exp (-π*x^2)) = 1 / (π + √π*a) := by
  calc
    _ = ∫ x : ℝ, ∫ u in Ioi (0:ℝ), lineKernel a u x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simpa only [sq_abs, lineKernel] using F_mul_gaussian_eq_integral_diff ha (abs_nonneg x) π
    _ = _ := by
      rw [← integral_integral_swap (lineKernel_integrable a), ← kernel_integral ha]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu => lineKernel_integral a hu

theorem line_integral {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (∫ x : ℝ, (1 - b * F a |x|) * exp (-π*x^2)) = 1 - b / (π + √π*a) := by
  have hi : Integrable (fun x : ℝ => F a |x| * exp (-π*x^2)) := by
    by_contra hn
    have h := line_integral_F ha
    rw [integral_undef hn] at h
    exact (by positivity : 0 < 1 / (π + √π*a)).ne h
  simp_rw [sub_mul, one_mul, mul_assoc b]
  rw [integral_sub (integrable_exp_neg_mul_sq pi_pos) (hi.const_mul _),
    integral_const_mul, line_integral_F ha, integral_gaussian, div_self pi_ne_zero, sqrt_one]
  ring

end Vortex.Rectangle
