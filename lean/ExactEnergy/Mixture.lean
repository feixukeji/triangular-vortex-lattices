import ExactIntegration.Kernel
import ExactEnergy.Collapse
import SQ.Radial

/-!
# The Gaussian mixture and planar collapse threshold

The rational representation of the dipolar multiplier yields the difference
of Gaussians in (diff). Integrating the mixture on the plane gives (bci).
Both exchanges of integrals below include a proof of absolute integrability.
-/

open MeasureTheory Set Real
open TriangularVortexLattices.ExactEnergy

noncomputable section

namespace Vortex

/-- The Laplace representation of the density of the Gaussian mixture. -/
private theorem nuDensity_laplace (a : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ y in Ioi (0 : ℝ), √y * exp (-((a ^ 2 + u) * y))) =
      π * nuDensity a u := by
  have hp : 0 < a ^ 2 + u := by positivity
  have hG : Gamma (1 / 2 + 1) = 1 / 2 * √π := by
    rw [Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Gamma_one_half_eq]
  have hp' : (1 / (a ^ 2 + u)) ^ (1 / 2 + 1 : ℝ) =
      1 / (√(a ^ 2 + u)) ^ 3 := by
    rw [show (1 / 2 + 1 : ℝ) = (1 / 2) * (3 : ℕ) by norm_num,
      Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      Real.sqrt_one, div_pow, one_pow]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0 : ℝ) < 1 / 2 + 1 by norm_num) hp
  simp only [add_sub_cancel_right, ← Real.sqrt_eq_rpow, hp', hG] at h
  rw [h, nuDensity]
  field_simp
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

private def resolventKernel (a r y u : ℝ) : ℝ :=
  (√y * exp (-(a ^ 2) * y) / π) * (exp (-y * u) - exp (-(r ^ 2 + y) * u))

private theorem resolventKernel_nonneg (a r y : ℝ) {u : ℝ} (hu : 0 < u) :
    0 ≤ resolventKernel a r y u := by
  unfold resolventKernel
  refine mul_nonneg (by positivity) (sub_nonneg.mpr (exp_le_exp.mpr ?_))
  nlinarith [mul_nonneg (sq_nonneg r) hu.le]

private theorem resolventKernel_integrable_u (a r : ℝ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (resolventKernel a r y) (Ioi (0 : ℝ)) := by
  have h : 0 < r ^ 2 + y := by positivity
  exact ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hy) 0).sub
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos h) 0)).const_mul _

private theorem resolventKernel_integral_u (a r : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ u in Ioi (0 : ℝ), resolventKernel a r y u) =
      (1 / π) * (r ^ 2 / (r ^ 2 + y) * (exp (-(a ^ 2) * y) / √y)) := by
  have h : 0 < r ^ 2 + y := by positivity
  unfold resolventKernel
  rw [integral_const_mul, integral_sub
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hy) 0)
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos h) 0),
    integral_exp_mul_Ioi (neg_neg_of_pos hy), integral_exp_mul_Ioi (neg_neg_of_pos h)]
  simp only [mul_zero, exp_zero, neg_div_neg_eq]
  field_simp
  rw [Real.sq_sqrt hy.le]
  ring

private theorem resolventKernel_integral_y (a r : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ y in Ioi (0 : ℝ), resolventKernel a r y u) =
      (1 - exp (-u * r ^ 2)) * nuDensity a u := by
  calc
    _ = ((1 - exp (-u * r ^ 2)) / π) *
        ∫ y in Ioi (0 : ℝ), √y * exp (-((a ^ 2 + u) * y)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      dsimp only [resolventKernel]
      rw [show -(r ^ 2 + y) * u = -u * r ^ 2 + -y * u by ring, exp_add,
        show -((a ^ 2 + u) * y) = -(a ^ 2) * y + -y * u by ring, exp_add]
      ring
    _ = _ := by
      rw [nuDensity_laplace a hu]
      field_simp

private theorem resolventKernel_integrable {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    Integrable (Function.uncurry (resolventKernel a r))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hcont : Continuous (Function.uncurry (resolventKernel a r)) := by
    unfold Function.uncurry resolventKernel
    fun_prop
  apply (integrable_prod_iff hcont.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact resolventKernel_integrable_u a r hy
  · refine ((integrableOn_rational ha hr).const_mul (1 / π)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change (1 / π) * _ = ∫ u in Ioi (0 : ℝ), ‖resolventKernel a r y u‖
    rw [← resolventKernel_integral_u a r hy]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact (Real.norm_of_nonneg (resolventKernel_nonneg a r y hu)).symm

/-- The dipolar multiplier is a positive mixture of differences of Gaussians.
The integral converges even when `a = 0`. -/
theorem F_eq_integral_diff {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    F a r = ∫ u in Ioi (0 : ℝ), (1 - exp (-u * r ^ 2)) * nuDensity a u := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), resolventKernel a r y u := by
      rw [F_eq_integral_rational ha hr, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun y hy =>
        (resolventKernel_integral_u a r hy).symm
    _ = _ := by
      rw [integral_integral_swap (resolventKernel_integrable ha hr)]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu => resolventKernel_integral_y a r hu

theorem integrableOn_diff {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    IntegrableOn (fun u => (1 - exp (-u * r ^ 2)) * nuDensity a u) (Ioi (0 : ℝ)) := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  by_contra hn
  have hpos : 0 < F a r := F_pos h
  rw [F_eq_integral_diff ha hr, integral_undef hn] at hpos
  exact (lt_irrefl _) hpos

/-- The Gaussian-damped version, including (diff) at `c = π`. -/
theorem F_mul_gaussian_eq_integral_diff {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (c : ℝ) :
    F a r * exp (-c * r ^ 2) =
      ∫ u in Ioi (0 : ℝ), (exp (-c * r ^ 2) - exp (-(c + u) * r ^ 2)) * nuDensity a u := by
  rw [F_eq_integral_diff ha hr, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [show -(c + u) * r ^ 2 = -u * r ^ 2 + -c * r ^ 2 by ring, exp_add]
  ring

end Vortex

namespace TriangularVortexLattices.ExactEnergy

open SQ Vortex

/-- Twice the integrand of the planar threshold after expanding the mixture. -/
private def planeKernel (a u : ℝ) (z : Plane) : ℝ :=
  2 * ((exp (-(2 * π) * ‖z‖ ^ 2) - exp (-(2 * π + u) * ‖z‖ ^ 2)) * nuDensity a u)

private theorem planeKernel_nonneg (a : ℝ) {u : ℝ} (hu : 0 < u) (z : Plane) :
    0 ≤ planeKernel a u z := by
  unfold planeKernel nuDensity
  have h : 0 ≤ exp (-(2 * π) * ‖z‖ ^ 2) - exp (-(2 * π + u) * ‖z‖ ^ 2) := by
    apply sub_nonneg.mpr
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hu.le (sq_nonneg ‖z‖)]
  positivity

private theorem planeKernel_integrable_z (a : ℝ) {u : ℝ} (hu : 0 < u) :
    Integrable (planeKernel a u) := by
  have hp : 0 < 2 * π := by positivity
  have hp' : 0 < 2 * π + u := by positivity
  exact (((integrable_gaussian_plane hp).sub (integrable_gaussian_plane hp')).mul_const
    (nuDensity a u)).const_mul _

private theorem planeKernel_integral_z (a : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ z : Plane, planeKernel a u z) = collapseKernel a u := by
  have hp : 0 < 2 * π := by positivity
  have hp' : 0 < 2 * π + u := by positivity
  unfold planeKernel collapseKernel
  rw [integral_const_mul, integral_mul_const,
    integral_sub (integrable_gaussian_plane hp) (integrable_gaussian_plane hp'),
    integral_gaussian_plane hp, integral_gaussian_plane hp']
  field_simp
  ring

private theorem planeKernel_integrable (a : ℝ) :
    Integrable (Function.uncurry (planeKernel a))
      ((volume.restrict (Ioi 0)).prod (volume : Measure Plane)) := by
  have hmeas : Measurable (Function.uncurry (planeKernel a)) := by
    unfold Function.uncurry planeKernel nuDensity
    fun_prop
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact planeKernel_integrable_z a hu
  · refine (collapseKernel_integrable a).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change collapseKernel a u = ∫ z : Plane, ‖planeKernel a u z‖
    simp_rw [Real.norm_of_nonneg (planeKernel_nonneg a hu _)]
    exact (planeKernel_integral_z a hu).symm

private theorem planeKernel_integral_u {a : ℝ} (ha : 0 ≤ a) (z : Plane) :
    (∫ u in Ioi (0 : ℝ), planeKernel a u z) =
      2 * (F a ‖z‖ * exp (-(2 * π) * ‖z‖ ^ 2)) := by
  unfold planeKernel
  rw [integral_const_mul, F_mul_gaussian_eq_integral_diff ha (norm_nonneg z)]

/-- Equality between the reciprocals in (b2) and (bci). -/
theorem collapseIntegral_eq_plane {a : ℝ} (ha : 0 ≤ a) :
    collapseIntegral a = 2 * ∫ z : Plane, F a ‖z‖ * exp (-(2 * π) * ‖z‖ ^ 2) := by
  calc
    _ = ∫ u in Ioi (0 : ℝ), ∫ z : Plane, planeKernel a u z :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu => (planeKernel_integral_z a hu).symm
    _ = _ := by
      rw [integral_integral_swap (planeKernel_integrable a), ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall (planeKernel_integral_u ha))

theorem integrable_plane_multiplier {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun z : Plane => F a ‖z‖ * exp (-(2 * π) * ‖z‖ ^ 2)) := by
  by_contra hn
  have hp := collapseIntegral_pos a
  rw [collapseIntegral_eq_plane ha, integral_undef hn, mul_zero] at hp
  exact (lt_irrefl _) hp

/-- The threshold computed in `Collapse.lean` agrees with the plane integral
in Theorem 1 for all nonnegative thicknesses. -/
theorem collapseThreshold_eq_plane {a : ℝ} (ha : 0 ≤ a) :
    collapseThreshold a =
      (2 * ∫ z : Plane, F a ‖z‖ * exp (-(2 * π) * ‖z‖ ^ 2))⁻¹ := by
  rw [collapseThreshold, collapseIntegral_eq_plane ha]

/-- Theorem 1(iii), evaluated directly for the planar definition of `b_c(0)`. -/
theorem collapseThreshold_plane_zero :
    (2 * ∫ z : Plane, F 0 ‖z‖ * exp (-(2 * π) * ‖z‖ ^ 2))⁻¹ = 2 * √2 := by
  rw [← collapseThreshold_eq_plane le_rfl, collapseThreshold_zero]

end TriangularVortexLattices.ExactEnergy

end
