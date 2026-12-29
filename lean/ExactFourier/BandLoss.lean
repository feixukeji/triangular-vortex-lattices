import ExactFourier.GramOrbit
import ExactFourier.FrameRow
import ExactFourier.ShiftResidual
import ExactFourier.TwoShifts

/-! # Concentration at a single orientation on a compatible torus

First apply the Gram estimate to the entire narrow annulus. A large row
selects two nearly saturated translations. Apply the estimate again, to
their residual vectors, on a wider annulus whose width depends on the loss.
-/
noncomputable section
open SQ SQ.Torus Finset
open TriangularVortexLattices.ExactCertificates
open scoped Real InnerProductSpace Classical
namespace Vortex.Rigidity
set_option maxHeartbeats 1800000
variable {T : Torus} {s w : ℝ}

private theorem small_gram (u : State T) (hs : 0 < s) (hs' : s ≤ 1)
    (hmin : Separated T s) (hsmall : 10^180 * nodeGap u ≤ s^4)
    (S : Finset Label) (hS : ∀ x ∈ S, |rad T x - 1| ≤ s^2/1000) :
    ∑ x ∈ S, ∑ y ∈ S,
      (if y-x = 0 ∨ integerDist nodes (rad T (y-x)) ≤ s^2/1000 then 0 else ‖A u.u (y-x)‖^2)
      ≤ (1/10^60:ℝ)^2 := by
  let r := s^2/1000
  let P (z : Label) := z ≠ 0 ∧ r < integerDist nodes (rad T z)
  let F (z : Label) := if P z then q u z else 0
  have hr : 0 < r := by unfold r; positivity
  have hd : r ≤ 1/100 := by unfold r; nlinarith
  have hf : ∀ V : Finset Label, (∀ z ∈ V, ‖pt T z‖ ≤ 3) → ∑ z ∈ V, F z ≤ 1/10^150 := by
    intro V hV
    have h := far_sum u (V.filter P) hr (by
      intro z hz
      obtain ⟨hv,hn,hj⟩ := mem_filter.mp hz
      refine ⟨hn,?_,hj.le⟩
      rw [← pt_sq]; nlinarith [hV _ hv,norm_nonneg (pt T z)])
    rw [sum_filter] at h
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    change (∑ z ∈ V, if P z then q u z else 0) * r^2 ≤ _
    apply h.trans
    unfold r
    linarith only [hsmall,nodeGap_nonneg u]
  have he := difference_bound hs hr.le hd hmin S hS F (by simp [F,P])
    (fun z => by unfold F; split <;> [exact (q_bounds u z).1; exact le_rfl]) hf
  rw [show r/s^2 = 1/1000 by unfold r; field_simp] at he
  refine le_trans (le_of_eq ?_) (he.trans (by norm_num))
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [F,P,r,q,← not_le,ne_eq,← not_or,ite_not]

theorem select_frame (u : State T) (hc : Compatible T) (hs : 0 < s) (hs' : s ≤ 1)
    (hmin : Separated T s) (hsmall : 10^180 * nodeGap u ≤ s^4)
    (S : Finset Label) (hS : ∀ x ∈ S, |rad T x - 1| ≤ s^2/1000)
    (hF : 6 - 1/10^60 ≤ ∑ x ∈ S, q u x) :
    ∃ a b : Label, Frame T a b ∧ loss u a b ≤ 1/10^50 := by
  let P := fun z => z = (0:Label) ∨ integerDist nodes (rad T z) ≤ s^2/1000
  let R := fun x => ∑ y ∈ S with P (y-x), ‖A u.u (y-x)‖
  have hn : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hF
    norm_num at hF
  obtain ⟨x,hx,hm⟩ := S.exists_max_image R hn
  have hg := orbit_bound u.u u.u S P (by simp [P,rad_neg]) (a := R x)
    (sum_nonneg fun _ _ => norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/10^60)
    hm (small_gram u hs hs' hmin hsmall S hS)
  rw [u.unit,one_pow,one_mul] at hg
  change (∑ y ∈ S, q u y) ≤ R x + 1/10^60 at hg
  obtain ⟨a,b,hf,hd⟩ := frame_row u hc hs hs' hmin (hS _ hx)
    (S.filter fun y => P (y-x)) (fun _ hy => hS _ (mem_filter.mp hy).1) (by
      intro y hy hyx _
      have hh := ((mem_filter.mp hy).2).resolve_left (sub_ne_zero.mpr hyx)
      obtain ⟨n,hn,he,_⟩ := nearest_node (rad_nonneg T (y-x))
      have h₂ : n ≠ 2 := by rintro rfl; exact (by decide : (2:ℤ) % 36 ∉ residues) hn.2
      exact ⟨n,by have := hn.1; omega,he ▸ hh⟩)
    (by norm_num : (0:ℝ) ≤ 2/10^60) (by norm_num)
    (show 6-2/10^60 ≤ R x by linarith only [hF,hg])
  exact ⟨a,b,hf,by linarith only [hd]⟩

private theorem shift_sum (u : State T) (hs : 0 < s)
    (S : Finset Label) (f : Label → Label) (hi : Function.Injective f)
    (h : ∀ x ∈ S, ‖pt T (f x)‖ ≤ 4 ∧ ∀ n : ℤ, s/1000 ≤ |rad T (f x) - n|) :
    (∑ x ∈ S, q u (f x))*s^2 ≤ 10^21 * nodeGap u := by
  have he := far_sum u (S.image f) (by positivity : 0 < s/1000) (by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨hu,hv⟩ := h x hx
    obtain ⟨n,_,hd,_⟩ := nearest_node (rad_nonneg T (f x))
    refine ⟨?_,?_,hd.symm ▸ hv n⟩
    · intro hz
      have := hv 0
      rw [hz,rad_zero,Int.cast_zero,sub_zero,abs_zero] at this
      linarith
    · rw [← pt_sq]; nlinarith [norm_nonneg (pt T (f x))])
  rw [sum_image hi.injOn] at he
  linarith only [he]

private def Good (T : Torus) (s : ℝ) (j x : Label) :=
  (∀ n : ℤ, s/1000 ≤ |rad T (x+j) - n|) ∧
    ∀ n : ℤ, s/1000 ≤ |rad T (x+j+j) - n|

private lemma sum_cost {x y z t D r δ : ℝ} (ht : t ≤ 3*(x+4*y+z)) (hx : x ≤ D/1000)
    (hy : y*r ≤ 10^21*δ) (hz : z*r ≤ 10^21*δ) (hp : 0 ≤ r) (hd : 0 ≤ D) (he : 0 ≤ δ) :
    t*r ≤ D/100*r + 10^23*δ := by
  linarith only [mul_le_mul_of_nonneg_right ht hp,hy,hz,
    mul_le_mul_of_nonneg_right hx hp,mul_nonneg hd hp,he]

private theorem residual_sum (u : State T) (hs : 0 < s) (hs' : s ≤ 1)
    (hmin : Separated T s) (hsmall : 10^180 * nodeGap u ≤ s^4)
    {j : Label} (hj : rad T j = 1) {D : ℝ} (hq : 1-q u j ≤ D)
    (hd : D ≤ 1/10^50) (hw : 0 ≤ w) (hw' : w ≤ 1/100) (hwidth : w^2*D ≤ s^4/10^40)
    (S : Finset Label) (hS : ∀ x ∈ S, |rad T x - 1| ≤ w)
    (hgood : ∀ x ∈ S, Good T s j x) :
    (∑ x ∈ S, q u x)*s^2 ≤ D/100*s^2 + 10^23 * nodeGap u := by
  have hD := (sub_nonneg.mpr (q_bounds u j).2).trans hq
  have hn : ‖pt T j‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pt_sq,hj,one_pow]
  obtain ⟨f,g,hf,hg,hr,hh⟩ := shift_residual u j
  have hf' : ‖f‖^2 ≤ 2*D := by linarith
  have hloc (V : Finset Label) (hV : ∀ z ∈ V, ‖pt T z‖ ≤ 3) :
      ∑ z ∈ V, ‖A f z‖^2 ≤ 10^5*D := by
    have ha := local_bessel u hs hs' hmin hsmall f V (fun z hz => (hV z hz).trans (by norm_num))
    have hb := local_bessel u hs hs' hmin hsmall f (V.image (· + j)) (by
      intro z hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      rw [pt_add]
      exact (norm_add_le _ _).trans (by linarith [hV k hk]))
    rw [sum_image (add_left_injective j).injOn] at hb
    have h := sum_le_sum (s := V) (fun z _ => hh z)
    rw [← mul_sum,sum_add_distrib] at h
    apply h.trans
    apply (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num : (0:ℝ) ≤ 2)).trans
    linarith only [hf',hD]
  have h₀ := band_bessel hs hw hw' hmin f g S hS hf' (by linarith) hd hwidth hloc
  have h₁ (x) (hx : x ∈ S) : ‖pt T (x+j)‖ ≤ 3 := by
    rw [pt_add]
    exact (norm_add_le _ _).trans (by linarith [band_norm (hS _ hx) hw'])
  have h₁' := shift_sum u hs S (· + j) (add_left_injective j)
    (fun x hx => ⟨(h₁ _ hx).trans (by norm_num),(hgood x hx).1⟩)
  have h₂ := shift_sum u hs S (fun x => x+j+j) ((add_left_injective j).comp (add_left_injective j))
    (by
      intro x hx
      refine ⟨?_,(hgood x hx).2⟩
      rw [pt_add]
      exact (norm_add_le _ _).trans (by linarith [h₁ x hx]))
  have ht := sum_le_sum (s := S) (fun z _ => hr z)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum] at ht
  exact sum_cost ht h₀ h₁' h₂ (sq_nonneg s) hD (nodeGap_nonneg u)

theorem loss_upper (u : State T) (hs : 0 < s) (hs' : s ≤ 1)
    (hmin : Separated T s) (hsmall : 10^180 * nodeGap u ≤ s^4)
    {a b : Label} (hf : Frame T a b) (hd : loss u a b ≤ 1/10^50)
    (hw : 0 ≤ w) (hw' : w ≤ s/1000) (hwidth : w^2*loss u a b ≤ s^4/10^40)
    (S : Finset Label) (hS : ∀ x ∈ S, |rad T x - 1| ≤ w) :
    (∑ x ∈ S, q u x)*s^2 ≤ (6 - loss u a b)*s^2 +
      2*(loss u a b/100*s^2 + 10^23 * nodeGap u) := by
  let V := S \ six a b
  let B := fun j => V.filter (Good T s j)
  have h₁ := (loss_bounds u hf).2
  have hh (j : Label) (hj : rad T j = 1) (hq : 1-q u j ≤ loss u a b) :=
    residual_sum u hs hs' hmin hsmall hj hq hd hw (by linarith) hwidth (B j)
      (fun _ h => hS _ (mem_sdiff.mp (mem_filter.mp h).1).1) (fun _ h => (mem_filter.mp h).2)
  have ha := hh a hf.1 (by linarith [(q_bounds u b).2])
  have hb := hh b hf.sides.1 (by linarith [(q_bounds u a).2])
  have hsub : S ⊆ six a b ∪ (B a ∪ B b) := by
    intro x hx
    by_cases hm : x ∈ six a b
    · exact mem_union_left _ hm
    have hv : x ∈ V := mem_sdiff.mpr ⟨hx,hm⟩
    obtain ⟨j,hj,h⟩ := two_shifts hs hs' hmin hf.1 hf.2 ((hS _ hx).trans hw') hm
    apply mem_union_right
    rw [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,h⟩)
  have hadd (A B : Finset Label) :
      ∑ x ∈ A ∪ B, q u x ≤ (∑ x ∈ A, q u x) + ∑ x ∈ B, q u x := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun x _ => (q_bounds u x).1)
  have he := (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => (q_bounds u x).1)).trans
    ((hadd _ _).trans (add_le_add le_rfl (hadd _ _)))
  have hd' : 6 - loss u a b = ∑ x ∈ six a b, q u x := by simp [loss]
  rw [hd']
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg s),ha,hb]

end Vortex.Rigidity
end
