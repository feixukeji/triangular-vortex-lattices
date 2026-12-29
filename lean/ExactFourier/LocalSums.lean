import ExactFourier.ContactGeometry
import ExactFourier.AnnulusPacking

/-! # Local multiplicities of a magnetic translation orbit

All bounds are for arbitrary finite subsets. In particular, choosing a
shell or taking its difference set does not require a choice of enumerator.
-/

noncomputable section
open SQ SQ.Torus Finset
open scoped Real InnerProductSpace Classical
namespace Vortex.Rigidity
set_option maxHeartbeats 1200000

variable {T : Torus} {s w : ℝ}

theorem overlap_norm {p : T.Phase} (v : Sp p) (x y : Label) :
    ‖⟪(rep p).U x v, (rep p).U y v⟫_ℂ‖ = ‖A v (y-x)‖ := by
  have he := (rep p).inner_U (-x) ((rep p).U x v) ((rep p).U y v)
  rw [(rep p).U_neg_U, (rep p).U_mul, inner_smul_right] at he
  refine (congrArg norm he.symm).trans ?_
  rw [norm_mul,norm_ph,one_mul,neg_add_eq_sub]
  rfl

theorem overlap_neg {p : T.Phase} (v : Sp p) (x : Label) :
    ‖A v (-x)‖ = ‖A v x‖ := by
  rw [A_def,(rep p).inner_U_right,neg_neg,norm_inner_symm,A_def]

theorem band_norm {k : Label} (hk : |rad T k - 1| ≤ w) (hw : w ≤ 1/100) :
    ‖pt T k‖ ≤ 11/10 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [pt_sq]
  linarith [(abs_le.mp hk).2]

theorem band_sub {x y : Label} (hx : |rad T x - 1| ≤ w) (hy : |rad T y - 1| ≤ w)
    (hw : w ≤ 1/100) : ‖pt T (y-x)‖ ≤ 3 := by
  rw [pt_sub]
  exact (norm_sub_le _ _).trans (by linarith [band_norm hx hw, band_norm hy hw])

theorem card_local (hs : 0 < s) (hs' : s ≤ 1) (hmin : Separated T s)
    (S : Finset Label) (hS : ∀ x ∈ S, ∀ y ∈ S, ‖pt T x - pt T y‖ ≤ 1) :
    (S.card:ℝ)*s^2 ≤ 400 := by
  have hd := disk_card hs zero_le_one (S.image (pt T))
    (by
      intro a ha b hb hne
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      obtain ⟨y,_,rfl⟩ := mem_image.mp hb
      exact pt_sep hmin (mt (congrArg _) hne))
    (by
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact hS _ hx _ hy)
  rw [card_image_of_injective _ (pt_inj T)] at hd
  apply (mul_le_mul_of_nonneg_right hd (sq_nonneg s)).trans
  rw [mul_assoc,← mul_pow,add_mul,div_mul_cancel₀ _ hs.ne',one_mul]
  nlinarith

private theorem pairs (hs : 0 < s) (hw : 0 ≤ w) (hmin : Separated T s)
    (S : Finset Label) (hS : ∀ x ∈ S, |rad T x - 1| ≤ w)
    {z : Label} (hz : z ≠ 0) :
    (((S ×ˢ S).filter (fun p => p.2 - p.1 = z)).card : ℝ) ≤
      100000 * (1+w/s^2)^2 := by
  let D := (S ×ˢ S).filter (fun p => p.2 - p.1 = z)
  let f := fun p : Label × Label => pt T p.2
  have hi : Set.InjOn f D := by
    rintro ⟨x,y⟩ hp ⟨a,b⟩ hq he
    have hy : y = b := pt_inj T he
    have h₁ : y-x = z := (mem_filter.mp hp).2
    have h₂ : b-a = z := (mem_filter.mp hq).2
    subst b
    exact Prod.ext (by simpa using congrArg (y - ·) (h₁.trans h₂.symm)) rfl
  change (D.card:ℝ) ≤ _
  rw [← card_image_iff.mpr hi]
  apply annulus_card hs hw (z := pt T z) (by rw [pt_norm]; exact hmin z hz)
  · intro a ha b hb hne
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    obtain ⟨q,_,rfl⟩ := mem_image.mp hb
    exact pt_sep hmin (fun e => hne (congrArg (pt T) e))
  · intro a ha
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨hxy,hz'⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    change y-x = z at hz'
    change |‖pt T y‖^2-1| ≤ w ∧ |‖pt T y-pt T z‖^2-1| ≤ w
    rw [← pt_sub,← hz',sub_sub_cancel,pt_sq,pt_sq]
    exact ⟨hS y hy,hS x hx⟩

/-- Sum over pairs by their translation difference. -/
theorem difference_bound (hs : 0 < s) (hw : 0 ≤ w) (hw' : w ≤ 1/100)
    (hmin : Separated T s) (S : Finset Label) (hS : ∀ x ∈ S, |rad T x - 1| ≤ w)
    (F : Label → ℝ) (hzero : F 0 = 0) (hpos : ∀ x, 0 ≤ F x) {C : ℝ}
    (hlocal : ∀ D : Finset Label, (∀ z ∈ D, ‖pt T z‖ ≤ 3) → ∑ z ∈ D, F z ≤ C) :
    ∑ x ∈ S, ∑ y ∈ S, F (y-x) ≤ 100000 * (1+w/s^2)^2 * C := by
  let f := fun p : Label × Label => p.2 - p.1
  let D := (S ×ˢ S).image f
  have hh := hlocal D (by
    intro z hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    exact band_sub (hS x hx) (hS y hy) hw')
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 100000 * (1+w/s^2)^2))
  rw [← sum_product',← sum_fiberwise_of_maps_to (g := f) (t := D)
    (fun p hp => mem_image_of_mem f hp),mul_sum]
  refine sum_le_sum fun z _ => ?_
  have he : (∑ p ∈ (S ×ˢ S).filter (fun p => f p = z), F (p.2 - p.1)) =
      ∑ _p ∈ (S ×ˢ S).filter (fun p => f p = z), F z :=
    sum_congr rfl fun p hp => congrArg F (mem_filter.mp hp).2
  rw [he,sum_const,nsmul_eq_mul]
  by_cases hz : z = 0
  · simp [hz,hzero]
  exact mul_le_mul_of_nonneg_right (pairs hs hw hmin S hS hz) (hpos z)

/-- A fixed disk can be covered by a bounded number of sets on which
all nonzero differences have squared length at most one half. -/
theorem local_cover {F : Label → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ S : Finset Label, (∀ x ∈ S, ∀ y ∈ S, ‖pt T x - pt T y‖ ≤ 1/2) →
      ∑ x ∈ S, F x ≤ C)
    (D : Finset Label) (hD : ∀ x ∈ D, ‖pt T x‖ ≤ 4) :
    ∑ x ∈ D, F x ≤ 2000*C := by
  let f := fun x => (⌊4*(pt T x).re⌋,⌊4*(pt T x).im⌋)
  let I := Finset.Icc (-16:ℤ) 16
  have hi {a : ℝ} (ha : |a| ≤ 4) : ⌊4*a⌋ ∈ I := by
    rw [show I = _ from rfl,mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; linarith [(abs_le.mp ha).1]
    · rw [← Int.lt_add_one_iff,Int.floor_lt]; push_cast; linarith [(abs_le.mp ha).2]
  have hf (x) (hx : x ∈ D) : f x ∈ I ×ˢ I :=
    mem_product.mpr ⟨hi ((Complex.abs_re_le_norm _).trans (hD _ hx)),
      hi ((Complex.abs_im_le_norm _).trans (hD _ hx))⟩
  have hd {x y : ℝ} (he : ⌊4*x⌋ = ⌊4*y⌋) : (x-y)^2 ≤ (1/4:ℝ)^2 := by
    have a := Int.floor_le (4*x)
    have b := Int.lt_floor_add_one (4*x)
    rw [he] at a b
    have h₁ := Int.floor_le (4*y)
    have h₂ := Int.lt_floor_add_one (4*y)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) 2
  rw [← sum_fiberwise_of_maps_to (g := f) (t := I ×ˢ I) hf]
  calc
    _ ≤ ∑ _ ∈ I ×ˢ I, C := by
      refine sum_le_sum fun p _ => h _ ?_
      intro x hx y hy
      have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
      apply le_of_sq_le_sq _ (by norm_num)
      rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
      linarith only [hd he₁,hd he₂]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num [I,Int.card_Icc]) hC

end Vortex.Rigidity
end
