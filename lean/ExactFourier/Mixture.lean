import ExactFourier.SpatialMean

/-!
# Normalization and the mixture of orientations

The first moment fixes the mean of the random amplitude. The second
moment inequality forces its variance to vanish. The same cell average
then identifies all two-point correlations with the pushforward of the
law by the measurable rotation.
-/

open SQ SQ.Torus MeasureTheory Set Filter TriangularVortexLattices.ExactEnergy
open scoped Real Topology

namespace Vortex
noncomputable section
set_option maxHeartbeats 600000

variable {μ : ProbabilityMeasure C(ℂ,ℂ)}

private theorem saturated_variance {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {A H : Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (hi : Integrable A ν) (hj : Integrable H ν)
    (hm : (∫ x, A x ∂ν) = 1) (hs : (∫ x, H x ∂ν) ≤ b)
    (he : ∀ᵐ x ∂ν, H x = A x ^ 2 * b) :
    (∫ x, H x ∂ν) = b ∧ ∀ᵐ x ∂ν, A x = 1 := by
  let R (x : Ω) := H x - (2*b) * A x + b
  have hr : Integrable R ν := (hj.sub (hi.const_mul _)).add (integrable_const _)
  have eq : ∀ᵐ x ∂ν, R x = (A x - 1)^2 * b := by
    filter_upwards [he] with x h
    unfold R
    rw [h]
    ring
  have hp : 0 ≤ᵐ[ν] R := by
    filter_upwards [eq] with x h
    change 0 ≤ R x
    rw [h]
    positivity
  have heq : (∫ x, R x ∂ν) = (∫ x, H x ∂ν) - b := by
    unfold R
    rw [integral_add (f := fun x => H x - (2*b)*A x)
      (hj.sub (hi.const_mul _)) (integrable_const _),
      integral_sub hj (hi.const_mul _),integral_const_mul,hm,integral_const]
    simp
    ring
  have hz : (∫ x, R x ∂ν) = 0 := le_antisymm
    (heq.trans_le (sub_nonpos.mpr hs)) (integral_nonneg_of_ae hp)
  refine ⟨sub_eq_zero.mp (heq.symm.trans hz),?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hp hr).mp hz,eq] with x hrx hex
  have h : (A x - 1)^2 * b = 0 := hex.symm.trans hrx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_right hb.ne'))

lemma tri_contact (t : State triTorus) : spectrum t (G 1) = theta triTorus (G 1) :=
  by simp [spectrum,theta,q_one_flux t triTorus_N]

open Vortex.Orientation

theorem StationaryDensity.mixture (hs : StationaryDensity μ) (t : State triTorus)
    (h1 : Integrable (planeDensity 0) (μ : Measure C(ℂ,ℂ)))
    (hmean : (∫ f, planeDensity 0 f ∂(μ : Measure C(ℂ,ℂ))) = 1)
    (hi : ∀ y, Integrable (fun f => (planeDensity y f)^2) (μ : Measure C(ℂ,ℂ)))
    (h2 : (∫ f, (planeDensity 0 f)^2 ∂(μ : Measure C(ℂ,ℂ))) ≤ theta triTorus (G 1))
    (hprof : ∀ᵐ f ∂(μ : Measure C(ℂ,ℂ)), ∃ (r c : ℂ) (A : ℝ),
      ‖r‖ = 1 ∧ 0 ≤ A ∧ ∀ z, planeDensity z f = A * density t (r * (z - c))) :
    (∫ f, (planeDensity 0 f)^2 ∂(μ : Measure C(ℂ,ℂ))) = theta triTorus (G 1) ∧
    ∃ η : ProbabilityMeasure Circle, ∀ y, planeCorrelation μ y =
      ∫ r, correlation t.u ((r : ℂ) * y) ∂(η : Measure Circle) := by
  let ν := (densityLaw μ : Measure Densities)
  have hp : ∀ᵐ d ∂ν, Represents t d (rotation t d) := by
    apply (ae_map_iff (continuous_densityProcess 0).aemeasurable ?_).mpr
    · filter_upwards [hprof] with f hf
      apply selected
      simpa only [densityProcess,ContinuousMap.coe_mk,zero_add] using hf
    · have hs := (closed_rep t).measurableSet
      exact hs.preimage (measurable_id.prodMk (measurable_angle t))
  let A := mean t (fun d => d 0)
  let H := mean t (fun d => (d 0)^2)
  have hF : Measurable (fun d : Densities => d 0) :=
    (show Continuous (fun d : Densities => d 0) by fun_prop).measurable
  have hG : Measurable (fun d : Densities => (d 0)^2) := hF.pow_const 2
  have hA : Integrable A ν ∧ (∫ d, A d ∂ν) = 1 := by
    have hi' : Integrable (fun d : Densities => d 0) ν := by
      rw [densityLaw_integrable μ hF]
      simpa only [densityProcess,ContinuousMap.coe_mk,zero_add] using h1
    obtain ⟨ha,he⟩ := expectation t hs hF hi'
    rw [densityLaw_integral μ hF] at he
    exact ⟨ha, he.trans (by simpa only [densityProcess,ContinuousMap.coe_mk,zero_add] using hmean)⟩
  have hH : Integrable H ν ∧ (∫ d, H d ∂ν) =
      ∫ f, (planeDensity 0 f)^2 ∂(μ : Measure C(ℂ,ℂ)) := by
    have hi' : Integrable (fun d : Densities => (d 0)^2) ν := by
      rw [densityLaw_integrable μ hG]
      simpa only [densityProcess,ContinuousMap.coe_mk,zero_add] using hi 0
    obtain ⟨hh,he⟩ := expectation t hs hG hi'
    rw [densityLaw_integral μ hG] at he
    exact ⟨hh,by simpa only [densityProcess,ContinuousMap.coe_mk,zero_add] using he⟩
  have hb : 0 < theta triTorus (G 1) := (zero_lt_one.trans_le (one_le_contact t)).trans_eq
    (tri_contact t)
  have he : ∀ᵐ d ∂ν, H d = A d ^ 2 * theta triTorus (G 1) := by
    filter_upwards [hp] with d hd
    obtain ⟨a,c,_,h⟩ := hd
    unfold A H
    rw [mean_eq t h, second_eq t h,tri_contact]
  obtain ⟨heq,hunit⟩ := saturated_variance hb hA.1 hH.1 hA.2 (hH.2.trans_le h2) he
  refine ⟨hH.2.symm.trans heq, (densityLaw μ).map (rotation t),fun y => ?_⟩
  have hc : Measurable (fun d : Densities => d 0 * d y) :=
    (show Continuous (fun d : Densities => d 0 * d y) by fun_prop).measurable
  have hc' : Integrable (fun d : Densities => d 0 * d y) ν := by
    rw [densityLaw_integrable μ hc]
    simpa only [densityProcess,ContinuousMap.coe_mk,zero_add] using planeCorrelation_integrable hi 0 y
  have hk : Continuous (fun r : Circle => correlation t.u (r.val*y)) :=
    (correlationMap t).continuous.comp (by fun_prop : Continuous (fun r : Circle => r.val*y))
  have hpair := (expectation t hs hc hc').2
  rw [densityLaw_integral μ hc] at hpair
  simp only [densityProcess,ContinuousMap.coe_mk,zero_add] at hpair
  change planeCorrelation μ y = ∫ r : Circle, correlation t.u (r.val*y) ∂(ν.map (rotation t))
  rw [planeCorrelation,← hpair,integral_map (measurable_rotation t).aemeasurable
    hk.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hp,hunit] with d hd hu
  obtain ⟨a,c,_,h⟩ := hd
  have ha : a = 1 := (mean_eq t h).symm.trans hu
  rw [pair_eq t h, ha,one_pow,one_mul]

end
end Vortex
