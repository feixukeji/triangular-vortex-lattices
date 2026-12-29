import ExactEnergy.RepulsiveTruncation

/-!
# Reduction of all large repulsive profiles to two affine endpoint problems

The two envelope problems are independent of the scale K, the rational
parameter s, and the choice of sign. After interpolation in u, both
physical targets use the same higher-jet correction argument.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

variable {s d c u t : ℝ} {X Y : ℝ → ℝ}

/-- The four pieces of (envelope), extended by zero past t = 2. -/
def envelope (u t : ℝ) :=
  let x := t-1
  if t ≤ 2 then
    if x ≤ -1/4 then 3*nodeQ 1
    else if x ≤ 2/25 then nodeQ 1 * (u-x+5*x^2)
    else if x ≤ 1/4 then 0 else -(1/1000000)
  else 0

lemma envelope_le (hd : 9 ≤ d) (hs : 0 < s) (hs' : s < 1) (hc : c = 4 ∨ c = -20*s/21)
    (ht : 0 ≤ t) :
    envelope (largeU (sigma d) c) t ≤ truncated (largeProfile s (sigma d) c) t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := largeProfile_envelope hd hs hs' hc
  unfold envelope truncated
  dsimp only
  split
  · split
    next h => exact h₁ _ (by linarith) h
    split
    next h => exact h₂ _ (by linarith) h
    split
    next h => exact h₃ _ (by linarith) h
    exact h₄ _ (by linarith)
  · exact le_rfl

lemma envelope_node (s d c : ℝ) {n : ℤ} (hn : n ∈ nodes) :
    envelope (largeU d c) n = truncated (largeProfile s d c) n := by
  rcases node_cases hn with rfl|h
  · norm_num [envelope,truncated]
  have h₃ : (3:ℝ) ≤ n := by exact_mod_cast h
  simp [envelope,truncated,show ¬(n:ℝ) ≤ 2 by linarith]

/-- A single affine endpoint verification, after the finite-system
correction and before the higher-jet correction. -/
def EnvelopeProblem (u : ℝ) : Prop :=
  ∃ X Y : ℝ → ℝ, Paired X Y ∧ Margin (fun t => envelope u t + X t) ∧ Margin Y

def blend (u : ℝ) (X Y : ℝ → ℝ) (t : ℝ) := (1-30*u)*X t + 30*u*Y t

lemma Margin.blend (hx : Margin X) (hy : Margin Y) (hu : 0 ≤ u) (hu' : u ≤ 1/30) :
    Margin (blend u X Y) := by
  constructor
  · intro t ht
    have h := mul_le_mul_of_nonneg_left (hx.lower t ht) (by linarith : 0 ≤ 1-30*u)
    have h' := mul_le_mul_of_nonneg_left (hy.lower t ht) (by positivity : 0 ≤ 30*u)
    unfold Repulsive.blend
    linarith only [h,h']
  · intro n hn
    simp [Repulsive.blend,hx.zero n hn,hy.zero n hn]

lemma envelope_blend (u : ℝ) : envelope u = blend u (envelope 0) (envelope (1/30)) := by
  funext t
  unfold blend envelope
  dsimp only
  split_ifs <;> ring

theorem EnvelopeProblem.interpolate (h₀ : EnvelopeProblem 0) (h₁ : EnvelopeProblem (1/30))
    (hu : 0 ≤ u) (hu' : u ≤ 1/30) : EnvelopeProblem u := by
  obtain ⟨X₀,Y₀,hxy₀,hx₀,hy₀⟩ := h₀
  obtain ⟨X₁,Y₁,hxy₁,hx₁,hy₁⟩ := h₁
  refine ⟨blend u X₀ X₁, blend u Y₀ Y₁,hxy₀.linear hxy₁ _ _,?_,hy₀.blend hy₁ hu hu'⟩
  have he : (fun t => envelope u t + blend u X₀ X₁ t) =
      blend u (fun t => envelope 0 t + X₀ t) (fun t => envelope (1/30) t + X₁ t) := by
    funext t
    rw [envelope_blend u]
    unfold blend
    ring
  rw [he]
  exact hx₀.blend hx₁ hu hu'

lemma Margin.truncate (hd : 9 ≤ d) (hs : 0 < s) (hs' : s < 1) (hc : c = 4 ∨ c = -20*s/21)
    (h : Margin (fun t => envelope (largeU (sigma d) c) t + X t)) :
    Margin (fun t => truncated (largeProfile s (sigma d) c) t + X t) := by
  constructor
  · intro t ht
    exact (h.lower t ht).trans (add_le_add_left (envelope_le hd hs hs' hc ht) _)
  · intro n hn
    rw [← envelope_node s (sigma d) c hn]
    exact h.zero n hn

theorem large_target (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
    (h₀ : EnvelopeProblem 0) (h₁ : EnvelopeProblem (1/30))
    (hd : 9 ≤ d) (hs : 0 < s) (hs' : s < 1) (hc : c = 4 ∨ c = -20*s/21)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 4)
    (hz : ∀ t, 0 ≤ t → target d (largeAmplitude (sigma d) c a) X t =
      largeProfile s (sigma d) c (t-1)) : Certificate d X := by
  have hc₀ : -1 ≤ c := by rcases hc with h|h <;> linarith
  have hc₁ : c ≤ 4 := by rcases hc with h|h <;> linarith
  have hσ := sigma_large hd
  obtain ⟨hu,hu'⟩ := largeU_bounds hσ hc₀
  obtain ⟨U,V,huv,hx,hy⟩ := h₀.interpolate h₁ hu.le hu'.le
  obtain ⟨_,_,h,hx',hy'⟩ := correct_truncation Im Ip hs.le hs'.le hσ hc₀ hc₁ hz huv
    (hx.truncate hd hs hs' hc) hy
  obtain ⟨hp,hp'⟩ := largeAmplitude_bounds hσ hc₀ ha ha'
  exact certificate_of_paired hp hp' h hx' hy'

lemma upper_normalized (d : ℝ) (hs : 0 < s) (hs' : s < 1) (ht : 0 ≤ t) :
    target d (largeAmplitude (sigma d) 4 4) (TPlus s) t =
      largeProfile s (sigma d) 4 (t-1) := by
  have he : 1 + (t-1) = t := by ring
  have hD : D s (1 + (t-1)) ≠ 0 := by rw [he]; exact (D_pos hs hs'.le ht).ne'
  simpa only [he,target,TPlus] using largeProfile_upper hD (sigma d)

lemma lower_normalized (d : ℝ) (hs : 0 < s) (hs' : s < 1) (ht : 0 ≤ t) :
    target d (largeAmplitude (sigma d) (-20*s/21) (20/21)) (TMinus s) t =
      largeProfile s (sigma d) (-20*s/21) (t-1) := by
  have he : 1 + (t-1) = t := by ring
  have hD : D s (1 + (t-1)) ≠ 0 := by rw [he]; exact (D_pos hs hs'.le ht).ne'
  simpa only [he,target,TMinus] using largeProfile_lower hD (sigma d)

/-- The same two endpoint envelopes yield both profiles at every K ≥ 9. -/
theorem both_large (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
    (h₀ : EnvelopeProblem 0) (h₁ : EnvelopeProblem (1/30)) (hd : 9 ≤ d) : Both d := by
  intro s hs hs'
  exact ⟨large_target Im Ip h₀ h₁ hd hs hs' (Or.inl rfl) (by norm_num : (0:ℝ) < 4) le_rfl
      (fun _ ht => upper_normalized d hs hs' ht),
    large_target Im Ip h₀ h₁ hd hs hs' (Or.inr rfl) (by norm_num : (0:ℝ) < 20/21) (by norm_num)
      (fun _ ht => lower_normalized d hs hs' ht)⟩

/-- For the three smaller values of K, the two normalized problems use
the stated upper and lower amplitudes directly. -/
def SmallProblem (d : ℝ) : Prop :=
  ∀ s, 0 < s → s < 1 →
    (∃ X Y : ℝ → ℝ, Paired X Y ∧
      AtNodes (fun t => target d (upperAmplitude d) (TPlus s) t + X t) ∧ AtNodes Y) ∧
    (∃ X Y : ℝ → ℝ, Paired X Y ∧
      AtNodes (fun t => target d (lowerAmplitude d) (TMinus s) t + X t) ∧ AtNodes Y)

theorem SmallProblem.both (h : SmallProblem d) (hd : 1 ≤ d) : Both d := by
  intro s hs hs'
  obtain ⟨⟨_,_,h₁,h₂,h₃⟩,⟨_,_,h₄,h₅,h₆⟩⟩ := h s hs hs'
  exact ⟨certificate_of_paired (upperAmplitude_bounds hd).1 (upperAmplitude_bounds hd).2 h₁ h₂ h₃,
    certificate_of_paired (lowerAmplitude_bounds hd).1 (lowerAmplitude_bounds hd).2 h₄ h₅ h₆⟩

/-- Coverage of exactly the allowed Eisenstein norms. -/
theorem both_of_cases (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
    (h₀ : EnvelopeProblem 0) (h₁ : EnvelopeProblem (1/30))
    (h₃ : SmallProblem 3) (h₄ : SmallProblem 4) (h₇ : SmallProblem 7)
    {K : ℕ} (hK : 1 < K) (hn : EisensteinNorm K) : Both K := by
  rcases hn.small hK with rfl|rfl|rfl|h
  · simpa only [Nat.cast_ofNat] using h₃.both (by norm_num)
  · simpa only [Nat.cast_ofNat] using h₄.both (by norm_num)
  · simpa only [Nat.cast_ofNat] using h₇.both (by norm_num)
  · exact both_large Im Ip h₀ h₁ (by exact_mod_cast h)

end Vortex.Repulsive
end
