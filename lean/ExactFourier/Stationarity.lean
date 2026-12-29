import ExactFourier.LimitMoments

/-! # Stationarity of the entire density process at a limiting random origin -/

open SQ SQ.Torus MeasureTheory Set Filter
open scoped Real Topology

namespace Vortex
noncomputable section

set_option maxHeartbeats 500000

def densityProcess (x : ℂ) (f : C(ℂ,ℂ)) : C(ℂ,ℝ) :=
  ⟨fun y => planeDensity (x+y) f,by unfold planeDensity; fun_prop⟩

theorem continuous_densityProcess (x : ℂ) : Continuous (densityProcess x) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(ℂ,ℂ) × ℂ => ‖p.1 (x+p.2)‖^2)
  fun_prop

variable {T : Torus}

private def sampleProcess (u : State T) (x : ℂ) : C(ℂ,ℝ) :=
  ⟨fun y => density u (x+y), (density_continuous u).comp (continuous_const.add continuous_id)⟩

private lemma sampleProcess_continuous (u : State T) : Continuous (sampleProcess u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (density_continuous u).comp (continuous_fst.add continuous_snd)

private lemma originLaw_densityProcess_integral (u : State T) (x : ℂ) {F : C(ℂ,ℝ) → ℝ}
    (hF : Continuous F) :
    (∫ f, F (densityProcess x f) ∂(originLaw u : Measure C(ℂ,ℂ))) =
      cellAvg T.ω (fun z => F (sampleProcess u z)) := by
  have hp (j z) : F (sampleProcess u (z-T.lat j)) = F (sampleProcess u z) := by
    congr 1
    apply ContinuousMap.ext
    intro y
    change density u (z-T.lat j+y) = density u (z+y)
    rw [sub_add_eq_add_sub]
    exact Complex.ofReal_injective (density_periodic u j _)
  rw [originLaw_integral u (F := fun f => F (densityProcess x f))
      (hF.comp (continuous_densityProcess x)),
    ← uniform_origin_translate T (f := fun z => F (sampleProcess u z))
      (hF.comp (sampleProcess_continuous u)) hp x]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => congrArg F (ContinuousMap.ext fun y => ?_)
  change ‖originField u p (x+y)‖^2 = density u (originPoint T p + x+y)
  rw [originField_density,add_comm (x+y), add_assoc]

def StationaryDensity (μ : ProbabilityMeasure C(ℂ,ℂ)) : Prop :=
  ∀ x, ProbabilityMeasure.map μ (densityProcess x) = ProbabilityMeasure.map μ (densityProcess 0)

theorem originLaw_stationary (u : State T) : StationaryDensity (originLaw u) := by
  intro x
  let ν (z : ℂ) := ProbabilityMeasure.map (originLaw u) (densityProcess z)
  have he (z : ℂ) (F : BoundedContinuousFunction C(ℂ,ℝ) ℝ) :
      (∫ d, F d ∂(ν z : Measure C(ℂ,ℝ))) = cellAvg T.ω (fun y => F (sampleProcess u y)) := by
    rw [show (ν z : Measure C(ℂ,ℝ)) =
      (originLaw u : Measure C(ℂ,ℂ)).map (densityProcess z) from rfl,
      integral_map (continuous_densityProcess z).aemeasurable F.continuous.aestronglyMeasurable]
    exact originLaw_densityProcess_integral u z F.continuous
  have ht : Tendsto (fun _ : ℕ => ν x) atTop (𝓝 (ν 0)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    simp_rw [he]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

variable {S : ℕ → Torus} (u : ∀ n, State (S n)) {μ : ProbabilityMeasure C(ℂ,ℂ)}

theorem originLaw_limit_stationary (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ)) :
    StationaryDensity μ := by
  intro x
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
    (continuous_densityProcess x)
  have he (n) := originLaw_stationary (u n) x
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ (continuous_densityProcess 0))

theorem StationaryDensity.integral {μ : ProbabilityMeasure C(ℂ,ℂ)}
    (hs : StationaryDensity μ) (x : ℂ) {F : C(ℂ,ℝ) → ℝ} (hF : Continuous F) :
    (∫ f, F (densityProcess x f) ∂(μ : Measure C(ℂ,ℂ))) =
      ∫ f, F (densityProcess 0 f) ∂(μ : Measure C(ℂ,ℂ)) := by
  have he : (μ : Measure C(ℂ,ℂ)).map (densityProcess x) =
      (μ : Measure C(ℂ,ℂ)).map (densityProcess 0) := congrArg Subtype.val (hs x)
  rw [← integral_map (continuous_densityProcess x).aemeasurable hF.aestronglyMeasurable,
    ← integral_map (continuous_densityProcess 0).aemeasurable hF.aestronglyMeasurable,he]

theorem StationaryDensity.secondMoment {μ : ProbabilityMeasure C(ℂ,ℂ)}
    (hs : StationaryDensity μ) (x : ℂ) :
    (∫ f, (planeDensity x f)^2 ∂(μ : Measure C(ℂ,ℂ))) =
      ∫ f, (planeDensity 0 f)^2 ∂(μ : Measure C(ℂ,ℂ)) := by
  simpa only [densityProcess,ContinuousMap.coe_mk,add_zero] using
    hs.integral x (F := fun d => (d 0)^2) (by fun_prop)

theorem StationaryDensity.pair {μ : ProbabilityMeasure C(ℂ,ℂ)}
    (hs : StationaryDensity μ) (x y : ℂ) :
    (∫ f, planeDensity x f * planeDensity (x+y) f ∂(μ : Measure C(ℂ,ℂ))) =
      ∫ f, planeDensity 0 f * planeDensity y f ∂(μ : Measure C(ℂ,ℂ)) := by
  simpa only [densityProcess,ContinuousMap.coe_mk,add_zero,zero_add] using
    hs.integral x (F := fun d => d 0 * d y) (by fun_prop)

end
end Vortex
