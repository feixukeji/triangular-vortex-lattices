import Vortex.Residual

/-!
# Plane Fourier transform of the damped dipolar multiplier

The width differences have a common sign in position space. Their absolute
integrals therefore reproduce the scalar collapse kernel. This justifies
Fubini even at zero thickness.
-/

open SQ MeasureTheory Set Filter
open TriangularVortexLattices.ExactEnergy
open scoped Real FourierTransform InnerProductSpace

noncomputable section
namespace Vortex

set_option maxHeartbeats 550000

def planeDipole (a : ℝ) (x : Plane) : ℂ :=
  (F a ‖x‖ * Real.exp (-(2*π)*‖x‖^2) : ℝ)

private def phaseG (ξ : Plane) (c : ℝ) (x : Plane) : ℂ :=
  Complex.exp (((-2*π*⟪x,ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * (Real.exp (-c*‖x‖^2) : ℂ)

private theorem phaseG_int (ξ : Plane) {c : ℝ} (hc : 0 < c) : Integrable (phaseG ξ c) := by
  refine (integrable_gaussian_plane hc).mono' (Continuous.aestronglyMeasurable
    (by unfold phaseG; fun_prop)) (Eventually.of_forall fun x => ?_)
  rw [phaseG,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem phaseG_eq (ξ : Plane) {c : ℝ} (hc : 0 < c) :
    (∫ x, phaseG ξ c x) = ((π/c * Real.exp (-(π^2*‖ξ‖^2)/c) : ℝ) : ℂ) := by
  rw [← fourier_gaussian_real hc ξ,Real.fourier_eq']
  rfl

private def phaseDifference (ξ : Plane) (a u : ℝ) (x : Plane) :=
  (phaseG ξ (2*π) x - phaseG ξ (2*π+u) x) * (nuDensity a u : ℂ)

private theorem phaseDifference_eq (ξ : Plane) (a u : ℝ) (x : Plane) :
    phaseDifference ξ a u x = Complex.exp (((-2*π*⟪x,ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      (((Real.exp (-(2*π)*‖x‖^2) - Real.exp (-(2*π+u)*‖x‖^2))*nuDensity a u : ℝ) : ℂ) := by
  simp only [phaseDifference,phaseG,Complex.ofReal_mul,Complex.ofReal_sub,← mul_sub,mul_assoc]

private theorem phaseDifference_int (ξ : Plane) (a : ℝ) :
    Integrable (Function.uncurry (phaseDifference ξ a))
      ((volume.restrict (Ioi 0)).prod (volume : Measure Plane)) := by
  have hm : Measurable (Function.uncurry (phaseDifference ξ a)) := by
    unfold Function.uncurry phaseDifference phaseG nuDensity
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    change Integrable (fun x => (phaseG ξ (2*π) x - phaseG ξ (2*π+u) x) *
      (nuDensity a u : ℂ))
    exact ((phaseG_int ξ Real.two_pi_pos).sub (phaseG_int ξ (by positivity :
      0 < 2*π+u))).mul_const (nuDensity a u : ℂ)
  · refine ((collapseKernel_integrable a).const_mul (1/2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    change 1/2 * collapseKernel a u = ∫ x : Plane, ‖phaseDifference ξ a u x‖
    have hp : 0 < 2*π+u := by positivity
    have hn (x : Plane) : ‖phaseDifference ξ a u x‖ =
        (Real.exp (-(2*π)*‖x‖^2) - Real.exp (-(2*π+u)*‖x‖^2)) * nuDensity a u := by
      rw [phaseDifference_eq,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real]
      apply Real.norm_of_nonneg
      refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) (by unfold nuDensity; positivity)
      exact mul_le_mul_of_nonneg_right (neg_le_neg (by linarith)) (sq_nonneg _)
    simp_rw [hn]
    rw [integral_mul_const,integral_sub (integrable_gaussian_plane Real.two_pi_pos)
      (integrable_gaussian_plane hp),integral_gaussian_plane Real.two_pi_pos,
      integral_gaussian_plane hp,collapseKernel]
    field_simp
    ring

def dualGaussian (r c : ℝ) : ℝ := π/c * Real.exp (-(π^2*r^2)/c)

def dualWidthDifference (a r u : ℝ) : ℝ :=
  (dualGaussian r (2*π) - dualGaussian r (2*π+u)) * nuDensity a u

theorem planeDipole_fourier {a : ℝ} (ha : 0 ≤ a) (ξ : Plane) :
    𝓕 (planeDipole a) ξ = ((∫ u in Ioi (0:ℝ), dualWidthDifference a ‖ξ‖ u : ℝ) : ℂ) := by
  calc
    _ = ∫ x : Plane, ∫ u in Ioi (0:ℝ), phaseDifference ξ a u x := by
        rw [Real.fourier_eq']
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp_rw [phaseDifference_eq]
        rw [integral_const_mul,integral_complex_ofReal,← F_mul_gaussian_eq_integral_diff ha
          (norm_nonneg x)]
        rfl
    _ = _ := by
        rw [← integral_integral_swap (phaseDifference_int ξ a),← integral_complex_ofReal]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        change 0 < u at hu
        have hp : 0 < 2*π+u := by positivity
        rw [dualWidthDifference,Complex.ofReal_mul,Complex.ofReal_sub]
        unfold phaseDifference dualGaussian
        rw [integral_mul_const,integral_sub (phaseG_int ξ Real.two_pi_pos) (phaseG_int ξ hp),
          phaseG_eq ξ Real.two_pi_pos,phaseG_eq ξ hp]

end Vortex
end
