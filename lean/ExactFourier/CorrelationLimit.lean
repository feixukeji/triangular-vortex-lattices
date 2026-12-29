import ExactFourier.Mixture
import ExactFourier.PlaneClassify
import ExactIntegration.LaguerreLimit

/-!
# Local uniform limits of the density correlations

The first theorem needs only convergence of two explicit Laguerre
observables. In particular no interpolation or certificate hypothesis
enters its proof. We then pass to the node defect via the interpolation
estimate for the contact energy and the fourth Laguerre mode.
-/

open SQ SQ.Torus MeasureTheory Set Filter TriangularVortexLattices.ExactEnergy
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Topology

namespace Vortex
noncomputable section
set_option maxHeartbeats 650000

def orientationMixture (t : State triTorus) (η : ProbabilityMeasure Circle) (y : ℂ) :=
  ∫ r, correlation t.u ((r : ℂ) * y) ∂(η : Measure Circle)

variable {S : ℕ → Torus} (u : ∀ n, State (S n))

theorem mixture_of_moments (t : State triTorus)
    (ha : Tendsto (fun n => spectrum (u n) (G 1)) atTop (𝓝 (theta triTorus (G 1))))
    (hB : Tendsto (fun n => B (u n) 4) atTop (𝓝 0)) :
    ∃ (η : ProbabilityMeasure Circle) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformly (fun n y => correlation (u (φ n)).u y)
        (orientationMixture t η) atTop := by
  obtain ⟨μ,φ,hφ,hμ⟩ := originLaw_subsequence u
  let v (n) : State (S (φ n)) := u (φ n)
  have hv : Tendsto (fun n => spectrum (v n) (G 1)) atTop (𝓝 (theta triTorus (G 1))) :=
    ha.comp hφ.tendsto_atTop
  have hcl := originLaw_limit_classified v hμ (hB.comp hφ.tendsto_atTop) t
  have hp : ∀ᵐ f ∂(μ : Measure C(ℂ,ℂ)), ∃ (r c : ℂ) (A : ℝ),
      ‖r‖ = 1 ∧ 0 ≤ A ∧ ∀ z, planeDensity z f = A * density t (r * (z - c)) := by
    filter_upwards [hcl] with f hf
    obtain ⟨A,r,c,hA,hr,he⟩ := hf
    have hr' : r ≠ 0 := norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero)
    refine ⟨r,-(c/r),A,hr,hA,fun z => ?_⟩
    rw [he,sub_neg_eq_add,mul_add,mul_div_cancel₀ _ hr']
  have hi := originLaw_limit_secondMoment v hμ hv
  obtain ⟨he,η,hη⟩ := (originLaw_limit_stationary v hμ).mixture t
    (originLaw_limit_density_le v hμ 0).1 (originLaw_limit_mean v hμ hv 0)
    (fun x => (hi x).1) (hi 0).2 hp
  have H : planeCorrelation μ = orientationMixture t η := funext hη
  exact ⟨η,φ,hφ,H ▸ originLaw_limit_locallyUniform v hμ hv he⟩

theorem contact_of_node_limit (I : FiniteInverse (-1))
    (hg : Tendsto (fun n => nodeGap (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => spectrum (u n) (G 1)) atTop (𝓝 (theta triTorus (G 1))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa using hg.const_mul Contact.M)
  intro n
  rw [Real.dist_eq]
  exact Contact.deficit_bound I (u n)

theorem mixture_of_node_limit (I : FiniteInverse (-1)) (t : State triTorus)
    (hg : Tendsto (fun n => nodeGap (u n)) atTop (𝓝 0)) :
    ∃ (η : ProbabilityMeasure Circle) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformly (fun n y => correlation (u (φ n)).u y)
        (orientationMixture t η) atTop :=
  mixture_of_moments u t (contact_of_node_limit u I hg) (B_limit I u hg 0)

end
end Vortex
