import ExactFourier.StationaryShift

/-!
# Cell averages in a stationary law with random orientation

Stationarity applies to every displacement of the form r(d)⁻¹ z, where
r(d) is the measurable orientation selected from the translation class.
Fubini turns this into exact identities for the spatial means and the
spatial second moments, even for unbounded random amplitudes.
-/

open SQ SQ.Torus MeasureTheory Set Filter TriangularVortexLattices.ExactEnergy
open scoped Real Topology

namespace Vortex
noncomputable section
set_option maxHeartbeats 650000

namespace Orientation

variable (t : State triTorus)

def displacement (d : Densities) (p : ℝ × ℝ) :=
  (rotation t d).val⁻¹ * originPoint triTorus p

def sample (d : Densities) (p : ℝ × ℝ) := shiftPlane (displacement t d p) d

def mean (F : Densities → ℝ) (d : Densities) :=
  ∫ p, F (sample t d p) ∂mu01

theorem measurable_sample : Measurable (Function.uncurry (sample t)) := by
  have h : Measurable (fun p : Densities × (ℝ × ℝ) => displacement t p.1 p.2) :=
    (measurable_subtype_coe.comp ((measurable_rotation t).comp measurable_fst)).inv.mul
      ((continuous_originPoint _).measurable.comp measurable_snd)
  exact continuous_shiftPlane.measurable.comp (h.prodMk measurable_fst)

variable {μ : ProbabilityMeasure C(ℂ,ℂ)}

theorem preserves_sample (hs : StationaryDensity μ) (p : ℝ × ℝ) :
    MeasurePreserving (fun d => sample t d p)
      (densityLaw μ : Measure Densities) (densityLaw μ) := by
  apply hs.preserves_dynamic (g := fun d => displacement t d p)
  · exact (measurable_subtype_coe.comp (measurable_rotation t)).inv.mul measurable_const
  · intro x d
    unfold displacement
    rw [rotation_shift]

theorem expectation (hs : StationaryDensity μ) {F : Densities → ℝ}
    (hF : Measurable F) (hi : Integrable F (densityLaw μ : Measure Densities)) :
    Integrable (mean t F) (densityLaw μ : Measure Densities) ∧
    (∫ d, mean t F d ∂(densityLaw μ : Measure Densities)) =
      ∫ d, F d ∂(densityLaw μ : Measure Densities) := by
  let : IsProbabilityMeasure mu01 := uniform_mu01
  let ν := (densityLaw μ : Measure Densities)
  have hp (p : ℝ × ℝ) {G : Densities → ℝ} (hG : Measurable G) :
      (∫ d, G (sample t d p) ∂ν) = ∫ d, G d ∂ν := by
    have h := preserves_sample t hs p
    exact (integral_map h.measurable.aemeasurable hG.aestronglyMeasurable).symm.trans
      (congrArg (fun m : Measure Densities => ∫ d, G d ∂m) h.map_eq)
  have hprod : Integrable (Function.uncurry (fun d p => F (sample t d p))) (ν.prod mu01) := by
    apply (integrable_prod_iff' (hF.comp (measurable_sample t)).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun p => (preserves_sample t hs p).integrable_comp_of_integrable hi,?_⟩
    have hn (p) : (∫ d, ‖F (sample t d p)‖ ∂ν) = ∫ d, ‖F d‖ ∂ν := hp p hF.norm
    simp only [Function.comp_apply,Function.uncurry_apply_pair,hn]
    exact integrable_const _
  refine ⟨hprod.integral_prod_left,?_⟩
  unfold mean
  rw [integral_integral_swap hprod]
  simp_rw [hp _ hF]
  simp [ν]

theorem sample_eq {d : Densities} {A : ℝ} {c : ℂ}
    (h : ∀ z, d z = A * density t ((rotation t d).val * z + c)) (p : ℝ × ℝ) (z : ℂ) :
    sample t d p z = A * ‖originField t p ((rotation t d).val*z+c)‖^2 := by
  change d (displacement t d p + z) = _
  rw [h,displacement,mul_add,mul_inv_cancel_left₀ (Circle.coe_ne_zero _),originField_density]
  ring_nf

theorem mean_eq {d : Densities} {A : ℝ} {c : ℂ}
    (h : ∀ z, d z = A * density t ((rotation t d).val * z + c)) :
    mean t (fun w => w 0) d = A := by
  unfold mean
  simp_rw [sample_eq t h]
  rw [integral_const_mul,origin_density_mean,mul_one]

theorem second_eq {d : Densities} {A : ℝ} {c : ℂ}
    (h : ∀ z, d z = A * density t ((rotation t d).val * z + c)) :
    mean t (fun w => (w 0)^2) d = A^2 * spectrum t (G 1) := by
  unfold mean
  simp_rw [sample_eq t h,mul_pow]
  rw [integral_const_mul,origin_density_secondMoment]

theorem pair_eq {d : Densities} {A : ℝ} {c : ℂ}
    (h : ∀ z, d z = A * density t ((rotation t d).val * z + c)) (y : ℂ) :
    mean t (fun w => w 0 * w y) d = A^2 * correlation t.u ((rotation t d).val*y) := by
  have he (p) : sample t d p 0 * sample t d p y =
      A^2 * (‖originField t p c‖^2 * ‖originField t p (c+(rotation t d).val*y)‖^2) := by
    rw [sample_eq t h,sample_eq t h,mul_zero,zero_add,add_comm _ c]
    ring
  unfold mean
  simp_rw [he]
  rw [integral_const_mul,origin_density_correlation]

end Orientation
end
end Vortex
