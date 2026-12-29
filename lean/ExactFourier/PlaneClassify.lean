import ExactFourier.HirotaClassify
import ExactFourier.HirotaDecay
import ExactFourier.Recurrence
import ExactIntegration.HirotaGrowth

/-!
# Classification of stationary limits by the fourth angular mass

The field law is supported on polynomially growing solutions of the
equianharmonic Hirota equation. Those with subcritical growth decay at
infinity, and stationarity eliminates every decaying nonzero sample.
-/

open SQ SQ.Torus MeasureTheory Filter
open scoped Real Topology

namespace Vortex
noncomputable section

theorem originLaw_limit_classified {S : ℕ → Torus} (u : ∀ n, State (S n))
    {μ : ProbabilityMeasure C(ℂ,ℂ)}
    (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    (hB : Tendsto (fun n => B (u n) 4) atTop (𝓝 0))
    (v : State triTorus) :
    ∀ᵐ f ∂(μ : Measure C(ℂ,ℂ)), ∃ (A : ℝ) (r c : ℂ), 0 ≤ A ∧ ‖r‖ = 1 ∧
      ∀ x, planeDensity x f = A * density v (r*x+c) := by
  filter_upwards [originLaw_limit_fieldBall u hμ, originLaw_limit_hirota u hμ hB,
    (originLaw_limit_stationary u hμ).decay_zero] with f hf' hh hs
  obtain ⟨m,hm⟩ := hf'
  have hzero (hd : Tendsto (fun x => planeDensity x f) (cocompact ℂ) (𝓝 0)) :
      ∃ (A : ℝ) (r c : ℂ), 0 ≤ A ∧ ‖r‖ = 1 ∧
        ∀ x, planeDensity x f = A * density v (r*x+c) :=
    ⟨0,1,0,le_rfl,norm_one,fun x => by rw [hs hd,zero_mul]⟩
  rcases hh.classify hm.1 v with ⟨A,b,p,q,he⟩ | ⟨A,b,r,c,hA,hr,he⟩
  · exact hzero (hirota_affine_decay he)
  rcases hirota_growth v f hm hA hr he with hd | ⟨K,hK,hr',he'⟩
  · exact hzero hd
  · exact ⟨K,r,c,hK,hr',he'⟩

end
end Vortex
