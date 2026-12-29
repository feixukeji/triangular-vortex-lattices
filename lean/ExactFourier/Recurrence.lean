import ExactFourier.Stationarity
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Stationary fields vanishing at infinity

Translation by one preserves the law of the entire density process. Poincaré
recurrence in the compact-open topology gives a single conull set of fields
on which the argument applies at every point of the plane simultaneously.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Vortex
noncomputable section

private def stepDensity (d : C(ℂ,ℝ)) : C(ℂ,ℝ) :=
  ⟨fun z => d (1 + z), by fun_prop⟩

private lemma continuous_stepDensity : Continuous stepDensity := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(ℂ,ℝ) × ℂ => p.1 (1 + p.2))
  fun_prop

private lemma stepDensity_iterate (n : ℕ) (d : C(ℂ,ℝ)) (x : ℂ) :
    (stepDensity^[n] d) x = d ((n : ℂ) + x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (stepDensity^[n] d) (1+x) = _
    rw [ih, Nat.cast_succ, add_assoc]

private lemma tendsto_step (x : ℂ) :
    Tendsto (fun n : ℕ => (n:ℂ) + x) atTop (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ) + -‖x‖)
  · intro n
    have h := norm_sub_le ((n:ℂ) + x) x
    rw [add_sub_cancel_right, Complex.norm_natCast] at h
    linarith
  · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem StationaryDensity.decay_zero {μ : ProbabilityMeasure C(ℂ,ℂ)}
    (hs : StationaryDensity μ) :
    ∀ᵐ f ∂(μ : Measure C(ℂ,ℂ)),
      Tendsto (fun x => planeDensity x f) (cocompact ℂ) (𝓝 0) →
        ∀ x, planeDensity x f = 0 := by
  let ν := (μ : Measure C(ℂ,ℂ)).map (densityProcess 0)
  have hp : MeasurePreserving stepDensity ν ν := by
    refine ⟨continuous_stepDensity.measurable, ?_⟩
    have he : stepDensity ∘ densityProcess 0 = densityProcess 1 := by
      funext f
      apply ContinuousMap.ext
      intro x
      change planeDensity (0 + (1 + x)) f = planeDensity (1 + x) f
      rw [zero_add]
    unfold ν
    rw [Measure.map_map continuous_stepDensity.measurable
      (continuous_densityProcess 0).measurable, he]
    exact congrArg Subtype.val (hs 1)
  have hr := ae_of_ae_map (continuous_densityProcess 0).aemeasurable
    hp.conservative.ae_frequently_mem_of_mem_nhds
  filter_upwards [hr] with f hf
  intro h x
  by_contra hn
  obtain ⟨U,V,hU,hV,hx,hz,hdis⟩ := t2_separation hn
  have hu : (fun d : C(ℂ,ℝ) => d x) ⁻¹' U ∈ 𝓝 (densityProcess 0 f) := by
    refine (show Continuous (fun d : C(ℂ,ℝ) => d x) by fun_prop).continuousAt
      (hU.mem_nhds ?_)
    change planeDensity (0+x) f ∈ U
    rwa [zero_add]
  have hv := (h.comp (tendsto_step x)).eventually (hV.mem_nhds hz)
  obtain ⟨n,hu',hv'⟩ := ((hf _ hu).and_eventually hv).exists
  rw [mem_preimage,stepDensity_iterate] at hu'
  change planeDensity (0+((n:ℂ)+x)) f ∈ U at hu'
  rw [zero_add] at hu'
  exact Set.disjoint_left.mp hdis hu' hv'

end
end Vortex
