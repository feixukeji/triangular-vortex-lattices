import ExactCertificates.MatrixFinal
import ExactIntegration.SharpContact

/-!
# Consequences of the two checked interpolation matrices

These estimates depend only on the inverse of the signed matrix and the
analytic interpolation bounds. In particular a small node gap by itself
suffices for compactness and classification of all correlation limits.
-/
open SQ SQ.Torus MeasureTheory Set Filter
open TriangularVortexLattices.ExactEnergy
open TriangularVortexLattices.ExactCertificates
open scoped Real Topology

noncomputable section
namespace TriangularVortexLattices.ExactCertificates.Interpolation

theorem exists_inverse {σ : ℝ} (hσ : |σ| = 1) : Nonempty (FiniteInverse σ) := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with h|h
  · rw [h]
    exact Bounds.positive_inverse
  · rw [h]
    exact Bounds.negative_inverse

theorem negative_enclosure : NegativeEnclosure := Bounds.matrix_enclosure14 false

/-- The infinite interpolation system on summable normalized jets. -/
theorem solve_signed {σ : ℝ} (hσ : |σ| = 1) (f : Coeff FinIndex) (t : Coeff TailIndex) :
    ∃ x z, M σ x + B σ z = f ∧ C σ hσ x + (z + E σ z) = t ∧
      ‖x‖ + ‖z‖ ≤ 1380000 * (‖f‖ + ‖t‖) ∧
      ∀ y w, M σ y + B σ w = f → C σ hσ y + (w + E σ w) = t → y = x ∧ w = z := by
  obtain ⟨I⟩ := exists_inverse hσ
  exact solve hσ I f t

theorem signed_interpolation {σ : ℝ} (hσ : |σ| = 1)
    (v w : ℤ → ℝ) (hs : Summable (inputNorm v w)) :
    ∃ (P : RadialPair) (F : ℝ → ℝ),
      (∀ s, restore F s = P.f s + σ * P.g s) ∧
      (∀ k : ℕ, ContDiff ℝ k F) ∧
      (∀ n ∈ nodes, F n = v n ∧ deriv F n = w n) ∧
      (∀ t : ℝ, 0 ≤ t → |iteratedDeriv 2 F t| / 2 ≤
        40145*1380000*(∑' k, inputNorm v w k)) := by
  obtain ⟨I⟩ := exists_inverse hσ
  obtain ⟨P,F,_,hP,hF,hj,hb⟩ := interpolate hσ I v w hs
  exact ⟨P,F,hP,hF,hj,hb⟩

theorem negative_interpolation (v w : ℤ → ℝ) (hs : Summable (inputNorm v w)) :
    ∃ (P : RadialPair) (F : ℝ → ℝ),
      (∀ s, restore F s = P.f s - P.g s) ∧
      (∀ k : ℕ, ContDiff ℝ k F) ∧
      (∀ n ∈ nodes, F n = v n ∧ deriv F n = w n) ∧
      (∀ t : ℝ, 0 ≤ t → |iteratedDeriv 2 F t| / 2 ≤
        40145*424000*(∑' k, inputNorm v w k)) := by
  obtain ⟨I⟩ := Bounds.negative_inverse
  exact interpolate_minus negative_enclosure I v w hs

theorem remove_extra_nodes :
    ∃ Q : RadialPair, ∀ S : ℝ → ℝ, AtNodes S →
      AtShells (fun x => restore S x + (Q.f x - Q.g x)) stableMargin := by
  obtain ⟨I⟩ := Bounds.negative_inverse
  exact shell_correction I

end TriangularVortexLattices.ExactCertificates.Interpolation

namespace Vortex
open TriangularVortexLattices.ExactCertificates.Interpolation

theorem contact_defect_le_node {T : Torus} (u : State T) :
    |deficit u (G 1)| ≤ Contact.sharpM * nodeGap u := by
  obtain ⟨I⟩ := Bounds.negative_inverse
  exact Contact.sharp_deficit negative_enclosure I u

variable {S : ℕ → Torus} (u : ∀ n, State (S n))

theorem node_gap_correlation_limits (t : State triTorus)
    (hg : Tendsto (fun n => nodeGap (u n)) atTop (𝓝 0)) :
    IsCompact (closure (range fun n => correlationMap (u n))) ∧
      ∀ f : C(ℂ,ℝ), MapClusterPt f atTop (fun n => correlationMap (u n)) →
        ∃ η : ProbabilityMeasure Circle, (f : ℂ → ℝ) = orientationMixture t η := by
  obtain ⟨I⟩ := Bounds.negative_inverse
  obtain ⟨D,hD⟩ := (contact_of_node_limit u I hg).bddAbove_range
  constructor
  · refine (correlations_compact_closure (max 0 D) (le_max_left _ _)).of_isClosed_subset
      isClosed_closure (closure_mono ?_)
    rintro _ ⟨n,rfl⟩
    exact ⟨S n,u n,le_max_of_le_right (hD (mem_range_self n)),rfl⟩
  · intro f hf
    obtain ⟨φ,hφ,ht⟩ := hf.tendsto_subseq
    let v (n) : State (S (φ n)) := u (φ n)
    obtain ⟨η,ψ,hψ,hη⟩ := mixture_of_node_limit v I t (hg.comp hφ.tendsto_atTop)
    refine ⟨η,funext fun y => tendsto_nhds_unique ?_
      ((tendstoLocallyUniformlyOn_univ.mpr hη).tendsto_at (mem_univ y))⟩
    exact ((tendstoLocallyUniformlyOn_univ.mpr
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht)).tendsto_at
      (mem_univ y)).comp hψ.tendsto_atTop

end Vortex
end
