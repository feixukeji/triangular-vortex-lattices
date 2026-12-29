import ExactFourier.SelectRotation

/-!
# Stationarity for displacement depending on the orientation

A shift by a measurable, translation-invariant function of the density
preserves the stationary law. Simple shifts reduce to ordinary stationarity
on the invariant fibers. Passage to the limit uses bounded continuous
test functions.
-/

open SQ SQ.Torus MeasureTheory Set Filter
open scoped Real Topology

namespace Vortex
noncomputable section
set_option maxHeartbeats 550000

abbrev Densities := C(ℂ,ℝ)
def densityLaw (μ : ProbabilityMeasure C(ℂ,ℂ)) : ProbabilityMeasure Densities :=
  μ.map (densityProcess 0)

theorem densityLaw_integral (μ : ProbabilityMeasure C(ℂ,ℂ)) {F : Densities → ℝ}
    (hF : Measurable F) :
    (∫ d, F d ∂(densityLaw μ : Measure Densities)) =
      ∫ f, F (densityProcess 0 f) ∂(μ : Measure C(ℂ,ℂ)) :=
  integral_map (continuous_densityProcess 0).aemeasurable hF.aestronglyMeasurable

theorem densityLaw_integrable (μ : ProbabilityMeasure C(ℂ,ℂ)) {F : Densities → ℝ}
    (hF : Measurable F) :
    Integrable F (densityLaw μ : Measure Densities) ↔
      Integrable (fun f => F (densityProcess 0 f)) (μ : Measure C(ℂ,ℂ)) :=
  integrable_map_measure hF.aestronglyMeasurable (continuous_densityProcess 0).aemeasurable

variable {μ : ProbabilityMeasure C(ℂ,ℂ)}

theorem StationaryDensity.preserves (hs : StationaryDensity μ) (x : ℂ) :
    MeasurePreserving (shiftPlane x) (densityLaw μ : Measure Densities) (densityLaw μ) := by
  have hc : Continuous (shiftPlane x) :=
    continuous_shiftPlane.comp (continuous_const.prodMk continuous_id)
  refine ⟨hc.measurable, ?_⟩
  have he : shiftPlane x ∘ densityProcess 0 = densityProcess x := by
    funext f
    apply ContinuousMap.ext
    intro z
    change planeDensity (0 + (x + z)) f = planeDensity (x + z) f
    rw [zero_add]
  change ((μ : Measure C(ℂ,ℂ)).map (densityProcess 0)).map _ = _
  rw [Measure.map_map hc.measurable (continuous_densityProcess 0).measurable, he]
  exact congrArg Subtype.val (hs x)

def dynamicShift (g : Densities → ℂ) (d : Densities) := shiftPlane (g d) d

theorem measurable_dynamicShift {g : Densities → ℂ} (hg : Measurable g) :
    Measurable (dynamicShift g) :=
  continuous_shiftPlane.measurable.comp (hg.prodMk measurable_id)

private theorem preserves_simple (hs : StationaryDensity μ) (g : SimpleFunc Densities ℂ)
    (hinv : ∀ x d, g (shiftPlane x d) = g d) :
    MeasurePreserving (dynamicShift g) (densityLaw μ : Measure Densities) (densityLaw μ) := by
  have hm := measurable_dynamicShift g.measurable
  refine ⟨hm, ?_⟩
  let ν := (densityLaw μ : Measure Densities)
  have part (s : Set Densities) (h : MeasurableSet s) :
      ν s = ∑ x ∈ g.range, ν (g ⁻¹' {x} ∩ s) := by
    have he : (⋃ x ∈ g.range, g ⁻¹' {x} ∩ s) = s := by
      ext d
      simp [g.mem_range_self]
    have hd : (g.range : Set ℂ).PairwiseDisjoint (fun x => g ⁻¹' {x} ∩ s) := by
      intro x _ y _ hxy
      exact Set.disjoint_left.mpr fun d hx hy =>
        hxy ((show g d = x from hx.1).symm.trans hy.1)
    exact (congrArg ν he.symm).trans (measure_biUnion_finset hd
      (fun x _ => (g.measurableSet_fiber x).inter h))
  ext s h
  rw [Measure.map_apply hm h,part _ (hm h),part s h]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : g ⁻¹' {x} ∩ dynamicShift g ⁻¹' s = shiftPlane x ⁻¹' (g ⁻¹' {x} ∩ s) := by
    ext d
    simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,dynamicShift,hinv]
    exact and_congr_right fun hd => by rw [hd]
  rw [he]
  exact (hs.preserves x).measure_preimage ((g.measurableSet_fiber x).inter h).nullMeasurableSet

theorem StationaryDensity.preserves_dynamic (hs : StationaryDensity μ)
    {g : Densities → ℂ} (hg : Measurable g) (hinv : ∀ x d, g (shiftPlane x d) = g d) :
    MeasurePreserving (dynamicShift g) (densityLaw μ : Measure Densities) (densityLaw μ) := by
  have hm := measurable_dynamicShift hg
  refine ⟨hm, ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro F
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  have h : StronglyMeasurable (id : ℂ → ℂ) := measurable_id.stronglyMeasurable
  let G (n : ℕ) := (h.approx n).comp g hg
  have hp (n : ℕ) := preserves_simple hs (G n) (by
    intro x d
    change h.approx n (g (shiftPlane x d)) = h.approx n (g d)
    rw [hinv])
  let ν := (densityLaw μ : Measure Densities)
  have ht : Tendsto (fun n => ∫ d, F (dynamicShift (G n) d) ∂ν)
      atTop (𝓝 (∫ d, F (dynamicShift g d) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun n => (F.continuous.measurable.comp (hp n).measurable).aestronglyMeasurable)
      (integrable_const _) (fun _ => Eventually.of_forall fun _ => F.norm_coe_le_norm _)
      (Eventually.of_forall fun d => ?_)
    have hw : Continuous (fun x => F (shiftPlane x d)) :=
      F.continuous.comp (continuous_shiftPlane.comp (continuous_id.prodMk continuous_const))
    exact (hw.tendsto _).comp (h.tendsto_approx (g d))
  have he (n) : (∫ d, F (dynamicShift (G n) d) ∂ν) = ∫ d, F d ∂ν := by
    rw [← integral_map (hp n).measurable.aemeasurable F.continuous.aestronglyMeasurable,
      (hp n).map_eq]
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end
end Vortex
