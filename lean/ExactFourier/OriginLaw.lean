import ExactFourier.FieldBall
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Tightness of random-origin field laws for arbitrary varying periods -/

open SQ SQ.Torus MeasureTheory Set Filter
open scoped Real Topology ENNReal

namespace Vortex
noncomputable section

set_option maxHeartbeats 750000

variable {T : Torus}

/-- The probability law of the magnetically translated physical field, in the
topology of uniform convergence on compact sets. -/
def originLaw (u : State T) : ProbabilityMeasure C(ℂ,ℂ) :=
  ProbabilityMeasure.map (⟨mu01,uniform_mu01⟩ : ProbabilityMeasure (ℝ × ℝ)) (originMap u)

theorem originLaw_measure (u : State T) :
    (originLaw u : Measure C(ℂ,ℂ)) = mu01.map (originMap u) :=
  rfl

theorem originLaw_apply (u : State T) {s : Set C(ℂ,ℂ)} (hs : MeasurableSet s) :
    (originLaw u : Measure C(ℂ,ℂ)) s = mu01 (originMap u ⁻¹' s) := by
  rw [originLaw_measure,Measure.map_apply (continuous_originMap u).measurable hs]

theorem originLaw_uniform_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ {T : Torus} (u : State T),
      (originLaw u : Measure C(ℂ,ℂ)) (fieldBall n)ᶜ ≤ ENNReal.ofReal ε := by
  have hp := submeanConstant_pos
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * submeanConstant * ε) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hp).atTop_mul_const hε
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (eventually_ge_atTop (∫ z, planeWeight z)))).exists
  refine ⟨n,fun {T} u => ?_⟩
  have := uniform_mu01
  rw [originLaw_apply u (fieldBall_closed _).isOpen_compl.measurableSet, ← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  let A := (n : ℝ) * submeanConstant
  have hA : 0 < A := by unfold A; positivity
  refine (measureReal_mono (μ := mu01)
    (s₂ := {p | A ≤ weightedMass (originField u p)}) ?_).trans
      ((mul_le_mul_iff_right₀ hA).mp ((origin_weightedMass_tail u A).trans hn'))
  intro p hp'
  exact le_of_not_gt fun h =>
    hp' (fieldBall_mono ((div_le_iff₀ hp).mpr h.le) (originMap_mem_fieldBall u p))

/-- Tightness holds for the family of all normalized finite-cell fields. -/
theorem originLaw_tight :
    IsTightMeasureSet {μ : Measure C(ℂ,ℂ) | ∃ (T : Torus) (u : State T), μ = originLaw u} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro δ hδ
  obtain ⟨ε,_,hε,hεδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  obtain ⟨n,hn⟩ := originLaw_uniform_tail (ENNReal.ofReal_pos.mp hε)
  refine ⟨fieldBall n,fieldBall_compact _,?_⟩
  rintro _ ⟨_,u,rfl⟩
  exact (hn u).trans hεδ.le

variable {S : ℕ → Torus} (u : ∀ n, State (S n))

theorem originLaw_precompact :
    IsCompact (closure (range fun n => originLaw (u n))) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply originLaw_tight.subset
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  exact ⟨S n,u n,rfl⟩

theorem originLaw_subsequence :
    ∃ (μ : ProbabilityMeasure C(ℂ,ℂ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => originLaw (u (φ n))) atTop (𝓝 μ) := by
  obtain ⟨μ,_,φ,hm,hμ⟩ := (originLaw_precompact u).tendsto_subseq
    (x := fun n => originLaw (u n)) fun n => subset_closure (mem_range_self _)
  exact ⟨μ,φ,hm,hμ⟩

theorem originLaw_limit_fieldBall {μ : ProbabilityMeasure C(ℂ,ℂ)}
    (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ)) :
    ∀ᵐ f ∂(μ : Measure C(ℂ,ℂ)), ∃ n : ℕ, f ∈ fieldBall n := by
  rw [ae_iff]
  by_contra hn
  obtain ⟨ε,_,hε,hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hn)
  obtain ⟨n,ht⟩ := originLaw_uniform_tail (ENNReal.ofReal_pos.mp hε)
  apply not_le.mpr hlt
  refine (measure_mono (t := (fieldBall n)ᶜ) ?_).trans ?_
  · exact fun f hf h => hf ⟨n,h⟩
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
    (fieldBall_closed n).isOpen_compl).trans ?_
  exact liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall (fun j => ht (u j))))

end
end Vortex
