import ExactEnergy.RepulsiveConvex

/-!
# Uniform finite tests for the signed residuals

The exact finite solve supplies the vanishing value and derivative at
each node. This also holds after subtracting the panel's quadratic
margin, so the Taylor checker can drop the first two coefficients there.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive
namespace Rows
open Elimination

variable {z σ d a t : ℝ}

variable {Im : FiniteInverse (-1)} {Ip : FiniteInverse 1} {k : Profile}

theorem signed_jets (I : FiniteInverse σ) (b : Free) {g : ℝ → ℝ}
    (hg : AtPositiveNodes g) {n : ℤ} (hn : n ∈ finiteNodes) :
    residual I g (b.wave σ) n = 0 ∧ HasDerivAt (residual I g (b.wave σ)) 0 n := by
  obtain ⟨hv,hd⟩ := residual_jets I hg (b.signed _) hn
  exact ⟨hv,((residual_nodes I hg (b.signed _)).diff ((mem_finiteNodes _).mp hn).1).hasDerivAt.congr_deriv hd⟩

theorem half_jets (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
    (m p : Free) (σ : ℝ) {g : ℝ → ℝ} (hg : AtPositiveNodes g) {n : ℤ} (hn : n ∈ finiteNodes) :
    half σ (residual Im g (m.wave (-1))) (residual Ip g (p.wave 1)) n = 0 ∧
    HasDerivAt (half σ (residual Im g (m.wave (-1))) (residual Ip g (p.wave 1))) 0 n := by
  obtain ⟨hm,hm'⟩ := signed_jets Im m hg hn
  obtain ⟨hp,hp'⟩ := signed_jets Ip p hg hn
  exact ⟨by simp [half,hm,hp],((hm'.add (hp'.const_mul σ)).const_mul (1/2)).congr_deriv (by ring)⟩

theorem compact_of_jets {p : ℕ → ℝ → ℝ} {R : ℝ → ℝ} (hc : Compact.Checked k p R)
    (h : ∀ n ∈ finiteNodes, ∀ z, 0 < z →
      Compact.mixed k p R z n = 0 ∧ HasDerivAt (Compact.mixed k p R z) 0 n)
    (hz : 0 < z) : CompactBound (Compact.mixed k p R z) := by
  intro t ht
  refine hc.bound ?_ hz ht.1 ht.2
  intro i hi u hu
  have he : Compact.mixed k (Compact.adjusted i p) R u =
      fun t => Compact.mixed k p R u t - 1/10^6 * (t-Compact.anchor i)^2 := by
    funext x
    simp only [Compact.mixed,Compact.adjusted,average_sub,average_const k hu.le]
    ring
  obtain ⟨hv,hd⟩ := h _ (Compact.anchor_mem i) _ hu
  rw [he,hi]
  refine ⟨by simp [hv],?_⟩
  have hm := (((hasDerivAt_id' (Compact.anchor i:ℝ)).sub_const (Compact.anchor i:ℝ)).pow 2).const_mul
    ((1:ℝ)/10^6)
  exact (hd.sub hm).congr_deriv (by norm_num)

structure ScalarRows (I : FiniteInverse (-1)) (k : Profile) : Prop where
  size : VectorTest I k 1 1
  bracket : ∀ i ≤ degreeBound k, (signedBracket I k 1 1 i).Positive
  compact : Compact.Checked k (q I k 1 1) (r k 1 1)

theorem ScalarRows.test (h : ScalarRows Im k) (hz : 0 < z) :
    ScalarTest Im (source k 1 1 z) (meanFree k z (free k 1 (-1))) := by
  refine ⟨h.size.bounds hz,positive Im k 1 1 hz h.bracket,?_⟩
  change CompactBound (solved Im k 1 1 z)
  rw [← mixed_eq Im k 1 1 hz]
  refine compact_of_jets h.compact ?_ hz
  intro n hn u hu
  rw [mixed_eq Im k 1 1 hu]
  exact signed_jets Im _ (source_nodes k 1 1 hu) hn

structure BilateralRows (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
    (k : Profile) (d a : ℝ) : Prop where
  minus : VectorTest Im k d a
  plus : VectorTest Ip k d a
  bracket : ∀ σ : ℝ, |σ| = 1 → ∀ i ≤ degreeBound k,
    (Bracket.half σ (signedBracket Im k d a i) (signedBracket Ip k d a i)).Positive
  direct : Compact.Checked k (bilateralQ Im Ip k d a) (r k d a)
  dual : Compact.Checked k (dualQ Im Ip k d a) 0

theorem BilateralRows.test (h : BilateralRows Im Ip k d a) (hz : 0 < z) :
    BilateralTest Im Ip (source k d a z) (meanFree k z (free k d (-1)))
      (meanFree k z (free k d 1)) := by
  refine ⟨h.minus.bounds hz,h.plus.bounds hz,
    fun σ hσ => positive_half Im Ip k d a σ hz (h.bracket σ hσ),?_⟩
  intro σ hσ
  change CompactBound (half σ (solved Im k d a z) (solved Ip k d a z))
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
  · rw [← mixed_direct Im Ip k d a hz]
    refine compact_of_jets h.direct ?_ hz
    intro n hn u hu
    rw [mixed_direct Im Ip k d a hu]
    exact half_jets Im Ip _ _ _ (source_nodes k d a hu) hn
  · rw [← mixed_dual Im Ip k d a hz]
    refine compact_of_jets h.dual ?_ hz
    intro n hn u hu
    rw [mixed_dual Im Ip k d a hu]
    exact half_jets Im Ip _ _ _ (source_nodes k d a hu) hn

end Rows
end Vortex.Repulsive
end
