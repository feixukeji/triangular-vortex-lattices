import ExactEnergy.RepulsiveCorrection
import ExactCertificates.FarTail

/-!
# Transferring the compact and far bounds to the exact approximation

At a compact point we expand the correction around a finite node. In
the far region we expand the corrected remainder around the nearest
node, which may lie beyond the last finite node.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

variable {R H : ℝ → ℝ} {t : ℝ}

def CompactBound (R : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 69, 1/10^6 * integerDist nodes t ^ 2 ≤ R t

def FarBound (R : ℝ → ℝ) : Prop :=
  ∃ (b : ℝ) (c d : ℤ → ℝ) (B L : ℝ),
    0 ≤ B ∧ 1/10^6 ≤ B/20-L ∧
    (∀ t, 69 ≤ t → B ≤ Far.bracket b c d t) ∧
    (∀ t, 66 ≤ t → |iteratedDeriv 2 (R - Far.part b c d) t| / 2 ≤ L)

structure FiniteBounds (R : ℝ → ℝ) : Prop where
  compact : CompactBound R
  far : FarBound R

lemma Correction.compact (h : Correction R H) (ht : t ∈ Icc (0:ℝ) 69) :
    |H t| ≤ 1/10^7 * integerDist nodes t ^ 2 := by
  obtain ⟨n,hn,he,hn'⟩ := nearest_node ht.1
  have hl : n ≤ 86 := by exact_mod_cast (show (n:ℝ) ≤ 86 by linarith [ht.2])
  obtain ⟨hv,hd⟩ := h.finite n ((mem_finiteNodes _).mpr ⟨hn,hl⟩)
  rw [he,sq_abs]
  have ha := Far.ray_taylor (fun t _ => h.smooth.contDiffAt (x := t)) hd h.curvature
    (show (0:ℝ) ≤ n by exact_mod_cast hn.1.le) ht.1
  rwa [hv,sub_zero] at ha

lemma Correction.far (h : Correction R H) (hr : ∀ u, 66 ≤ u → ContDiffAt ℝ 2 R u)
    (hb : FarBound R) (ht : 69 ≤ t) :
    9/10^7 * integerDist nodes t ^ 2 ≤ (R + H) t := by
  obtain ⟨b,c,d,B,L,hB,hL,h₁,h₂⟩ := hb
  have hc (x : ℝ) (hx : 66 ≤ x) :
      |iteratedDeriv 2 (R + H - Far.part b c d) x| / 2 ≤ L + 1/10^7 := by
    have hs : ContDiffAt ℝ (2:ℕ) (R - Far.part b c d) x :=
      (hr x hx).sub (Far.part_smooth b c d hx)
    rw [add_sub_right_comm,iteratedDeriv_add hs h.smooth.contDiffAt]
    linarith only [abs_add_le (iteratedDeriv 2 (R - Far.part b c d) x) (iteratedDeriv 2 H x),
      h₂ x hx,h.curvature x (by linarith)]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hL] : 9/10^7 ≤ B/20-(L+1/10^7))
    (sq_nonneg _)).trans (Far.tail_bound b c d
      (fun x hx => (hr x hx).add h.smooth.contDiffAt) (fun n hn _ => h.exactZeros n hn)
      hc hB h₁ ht)

theorem Correction.margin (h : Correction R H) (hr : ∀ u, 66 ≤ u → ContDiffAt ℝ 2 R u)
    (hb : FiniteBounds R) : Margin (R+H) := by
  refine ⟨fun t ht => ?_,fun n hn => (h.exactZeros n hn).1⟩
  rcases le_total 69 t with ht'|ht'
  · exact h.far hr hb.far ht'
  have hi : t ∈ Icc (0:ℝ) 69 := ⟨ht,ht'⟩
  rw [Pi.add_apply]
  linarith only [(abs_le.mp (h.compact hi)).1,hb.compact t hi]

theorem Margin.atNodes (h : Margin R) : AtNodes R :=
  ⟨fun t ht => (mul_le_mul_of_nonneg_right (by norm_num [epsilon₀] : epsilon₀ ≤ 9/10^7)
    (sq_nonneg _)).trans (h.lower t ht),h.zero⟩

variable {σ : ℝ} {g b : ℝ → ℝ} {I : FiniteInverse σ}

lemma residual_ray (hg : ∀ u, 66 ≤ u → ContDiffAt ℝ 2 g u) (hb : Signed σ b) :
    ∀ u, 66 ≤ u → ContDiffAt ℝ 2 (residual I g b) u :=
  fun _ hu => (hg _ hu).add (approximation_signed I hb).smooth.contDiffAt

/-- The scalar problem uses one signed approximation. -/
theorem scalar_margin (hσ : |σ| = 1) (I : FiniteInverse σ) (hg : AtPositiveNodes g)
    (hr : ∀ u, 66 ≤ u → ContDiffAt ℝ 2 g u) (hb : Signed σ b)
    (ht : TailBudget (residual I g b)) (hf : FiniteBounds (residual I g b)) :
    ∃ X, Signed σ X ∧ Margin (g+X) := by
  obtain ⟨H,hx,h⟩ := correct_residual hσ I hg hb ht
  refine ⟨_,hx,?_⟩
  rw [← add_assoc]
  exact h.margin (residual_ray hr hb) hf

/-- The joint tests use the half-sum of the two signed residuals
on the direct side and the half-difference on the Fourier side. -/
structure JointBounds (M P : ℝ → ℝ) : Prop where
  minus : TailBudget M
  plus : TailBudget P
  direct : FiniteBounds (half 1 M P)
  dual : FiniteBounds (half (-1) M P)

theorem bilateral_margin (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1) {m p : ℝ → ℝ}
    (hg : AtPositiveNodes g) (hr : ∀ u, 66 ≤ u → ContDiffAt ℝ 2 g u)
    (hm : Signed (-1) m) (hp : Signed 1 p)
    (hf : JointBounds (residual Im g m) (residual Ip g p)) :
    ∃ X Y, Paired X Y ∧ Margin (fun t => g t + X t) ∧ Margin Y := by
  obtain ⟨H₁,hx,h₁⟩ := correct_residual (by norm_num) Im hg hm hf.minus
  obtain ⟨H₂,hy,h₂⟩ := correct_residual (by norm_num) Ip hg hp hf.plus
  have hall (σ : ℝ) (hσ : |σ| = 1)
      (hb : FiniteBounds (half σ (residual Im g m) (residual Ip g p))) :
      Margin (half σ (residual Im g m + H₁) (residual Ip g p + H₂)) := by
    rw [half_add]
    apply (h₁.half h₂ (residual_nodes Im hg hm) (residual_nodes Ip hg hp) hσ).margin _ hb
    intro x hu
    exact contDiffAt_const.mul ((residual_ray hr hm x hu).add
      (contDiffAt_const.mul (residual_ray hr hp x hu)))
  refine ⟨_,_,hx.paired hy,?_,?_⟩
  · convert hall 1 (by norm_num) hf.direct using 1
    funext t
    simp only [half,residual,Pi.add_apply]
    ring
  · convert hall (-1) (by norm_num) hf.dual using 1
    funext t
    simp only [half,residual,Pi.add_apply]
    ring

end Vortex.Repulsive
end
