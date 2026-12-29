import ExactEnergy.RepulsiveJets

/-!
# The finite large-K envelope and both signed corrections

Only the two affine endpoint waves corresponding to u = 0, 1/30
are needed. We prove the transfer to every higher flux, including
the infinite interpolation and the quadratic loss at nearest nodes.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

variable {s d c t : ℝ} {n : ℤ} {X Y F H : ℝ → ℝ}

lemma node_cases (hn : n ∈ nodes) : n = 1 ∨ 3 ≤ n := by
  have h₂ : n ≠ 2 := by
    intro e
    subst n
    exact (by decide : (2:ℤ) % 36 ∉ residues) hn.2
  have hp := hn.1
  omega

lemma distance_at_first (ht : t ≤ 2) : integerDist nodes t = |t-1| := by
  obtain ⟨n,hn,he⟩ := integerDist_attained ⟨1,one_mem_nodes⟩ t
  rcases node_cases hn with rfl|h
  · simpa using he
  refine le_antisymm (by simpa using integerDist_le one_mem_nodes t) ?_
  have h₃ : (3:ℝ) ≤ n := by exact_mod_cast h
  rw [he,abs_of_nonpos (by linarith : t-n ≤ 0),abs_le]
  constructor <;> linarith

lemma distance_at_higher (ht : 2 ≤ t) :
    ∃ n ∈ nodes, 3 ≤ n ∧ integerDist nodes t = |t-n| := by
  obtain ⟨n,hn,he⟩ := integerDist_attained ⟨1,one_mem_nodes⟩ t
  rcases node_cases hn with rfl|h
  · have h₃ : (3:ℤ) ∈ nodes := ⟨by decide,by decide⟩
    refine ⟨3,h₃,le_rfl,le_antisymm (integerDist_le h₃ t) ?_⟩
    rw [he,Int.cast_one,Int.cast_ofNat,abs_of_nonneg (by linarith : 0 ≤ t-1),abs_le]
    constructor <;> linarith
  · exact ⟨n,hn,h,he⟩

/-- A provisional target specified only on the near interval. -/
def truncated (H : ℝ → ℝ) (t : ℝ) := if t ≤ 2 then H (t-1) else 0

lemma Restores.error (h : Restores (largeProfile s d c) F)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 31 < d) (hc : -1 ≤ c) (hc' : c ≤ 4)
    (ht : 0 ≤ t) :
    |largeProfile s d c (t-1) - F t - truncated (largeProfile s d c) t| ≤
      (1/10^8 + 1/10^10) * integerDist nodes t ^ 2 := by
  rw [truncated]
  split
  next h₂ =>
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,distance_at_first h₂,sq_abs]
    exact (h.at_first ht).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  next h₂ =>
    obtain ⟨n,hn,hn',he⟩ := distance_at_higher (le_of_not_ge h₂)
    rw [sub_zero,he,sq_abs]
    exact h.at_higher hs hs' hd hc hc' (le_of_not_ge h₂) hn hn'

/-- The provisional margin 9⋅10⁻⁷ leaves room for both the finite-system
correction and the higher-jet correction. -/
structure Margin (S : ℝ → ℝ) : Prop where
  lower : ∀ t, 0 ≤ t → 9/10^7 * integerDist nodes t ^ 2 ≤ S t
  zero : ∀ n ∈ nodes, S n = 0

lemma Margin.perturb {S R : ℝ → ℝ} (h : Margin S)
    (he : ∀ t, 0 ≤ t → |R t - S t| ≤ (1/10^8 + 1/10^10) * integerDist nodes t ^ 2) :
    AtNodes R := by
  constructor
  · intro t ht
    have h₁ := h.lower t ht
    have h₂ := (abs_le.mp (he t ht)).1
    unfold epsilon₀
    linarith only [h₁,h₂,sq_nonneg (integerDist nodes t)]
  · intro n hn
    have h₁ := he n (by exact_mod_cast hn.1.le)
    have hz : integerDist nodes n = 0 :=
      le_antisymm ((integerDist_le hn n).trans (by simp)) (integerDist_nonneg _ _)
    simpa [hz,h.zero n hn] using h₁

/-- The finite residues need only the truncated target. The correction
interpolates the omitted data in each sign, with the errors cancelling
to first order in the difference. -/
theorem correct_truncation (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 31 < d) (hc : -1 ≤ c) (hc' : c ≤ 4)
    {Z : ℝ → ℝ} (hz : ∀ t, 0 ≤ t → Z t = largeProfile s d c (t-1))
    (hxy : Paired X Y)
    (hx : Margin (fun t => truncated (largeProfile s d c) t + X t)) (hy : Margin Y) :
    ∃ X' Y', Paired X' Y' ∧ AtNodes (fun t => Z t + X' t) ∧ AtNodes Y' := by
  obtain ⟨Rm,M,gm,em,hm⟩ := restore_higher (by norm_num) Im hs hs' hd hc hc'
  obtain ⟨Rp,P,gp,ep,hp⟩ := restore_higher (by norm_num) Ip hs hs' hd hc hc'
  have h := hxy.linear (paired_of_signed Rm Rp gm gp em ep) 1 (-1)
  refine ⟨_,_,h,hx.perturb ?_,hy.perturb ?_⟩
  · intro t ht
    have h₁ := abs_le.mp (hm.error hs hs' hd hc hc' ht)
    have h₂ := abs_le.mp (hp.error hs hs' hd hc hc' ht)
    rw [hz t ht,abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  · intro t ht
    have h₁ := abs_le.mp (hm.error hs hs' hd hc hc' ht)
    have h₂ := abs_le.mp (hp.error hs hs' hd hc hc' ht)
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end Vortex.Repulsive
end
