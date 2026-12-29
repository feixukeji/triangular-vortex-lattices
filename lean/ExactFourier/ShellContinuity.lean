import ExactFourier.ShellFilter
import ExactFourier.OriginLaw
import Mathlib.MeasureTheory.Measure.Support

/-! # Continuity of the plane shell tests on polynomial growth sets -/

open SQ SQ.Torus MeasureTheory Set Filter
open scoped Real Topology ENNReal SchwartzMap FourierTransform ContDiff

namespace Vortex
noncomputable section

set_option maxHeartbeats 750000

lemma integrable_mu01_real {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Integrable F mu01 := by
  unfold mu01
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma schwartz_integrable_fourth (g : 𝓢(ℂ,ℂ)) :
    Integrable (fun z : ℂ => (1+‖z‖)^4 * ‖g z‖) := by
  have hg := g.continuous
  refine ((g.integrable.norm.add (g.integrable_pow_mul volume 4)).const_mul
    ((2 : ℝ) ^ (4-1 : ℕ))).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg z) 4)
    (norm_nonneg (g z))).trans_eq ?_
  rw [mul_assoc,one_pow,add_mul,one_mul,Pi.add_apply]

theorem densityFilter_continuousOn (g : 𝓢(ℂ,ℂ)) (M : ℝ) :
    ContinuousOn (fun f : C(ℂ,ℂ) => densityFilter g f) (fieldBall M) := by
  have hg := g.continuous
  unfold densityFilter
  refine continuousOn_of_dominated ?_ ?_ ((schwartz_integrable_fourth g).const_mul M) ?_
  · intro f _
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro f hf
    filter_upwards with z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have h := hf.2 (-z)
    rw [norm_neg] at h
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
  · filter_upwards with z
    exact Continuous.continuousOn (by fun_prop)

variable {ψ : ℂ → ℂ}

lemma shellTest_schwartz (hc : HasCompactSupport ψ) (hd : ContDiff ℝ ∞ ψ) :
    ∃ g : 𝓢(ℂ,ℂ), (g : ℂ → ℂ) = 𝓕⁻ (shellMultiplier * ψ) := by
  let φ := hc.mul_left.toSchwartzMap (shellMultiplier_smooth.mul hd)
  refine ⟨𝓕⁻ φ,?_⟩
  rw [SchwartzMap.fourierInv_coe]
  rfl

theorem shellTest_continuousOn (hc : HasCompactSupport ψ) (hd : ContDiff ℝ ∞ ψ) (M : ℝ) :
    ContinuousOn (fun f : C(ℂ,ℂ) => densityFilter (𝓕⁻ (shellMultiplier * ψ)) f) (fieldBall M) := by
  obtain ⟨g,hg⟩ := shellTest_schwartz hc hd
  rw [← hg]
  exact densityFilter_continuousOn g M

theorem densityFilter_integrable {M : ℝ} {f : C(ℂ,ℂ)} (hf : f ∈ fieldBall M) (g : 𝓢(ℂ,ℂ)) :
    Integrable (fun z : ℂ => g z * ((‖f (-z)‖ ^ 2 : ℝ) : ℂ)) := by
  have hg := g.continuous
  refine ((schwartz_integrable_fourth g).const_mul M).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with z
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h := hf.2 (-z)
  rw [norm_neg] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

theorem shellTest_origin_integrable {T : Torus} (u : State T)
    (hc : HasCompactSupport ψ) (hd : ContDiff ℝ ∞ ψ) :
    Integrable (fun p => ‖densityFilter (𝓕⁻ (shellMultiplier * ψ)) (originField u p)‖ ^ 2) mu01 := by
  obtain ⟨g,hg⟩ := shellTest_schwartz hc hd
  obtain ⟨B,hB⟩ := originField_bounded u
  rw [← hg]
  refine integrable_mu01_real (Continuous.pow (Continuous.norm ?_) 2)
  have hgc := g.continuous
  unfold densityFilter
  refine continuous_of_dominated ?_ ?_ (g.integrable.norm.mul_const (B^2)) ?_
  · intro p
    have hfc := (originField_LLL u p).cont
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro p
    filter_upwards with z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB _ _) 2) (norm_nonneg _)
  · filter_upwards with z
    have hfc : Continuous (fun p => originField u p (-z)) :=
      (continuous_originField u).comp (f := fun p : ℝ × ℝ => (p,-z)) (by fun_prop)
    exact continuous_const.mul (Complex.continuous_ofReal.comp (hfc.norm.pow 2))

end
end Vortex
