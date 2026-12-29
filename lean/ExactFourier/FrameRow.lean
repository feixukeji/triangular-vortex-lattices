import ExactFourier.ContactGeometry
import ExactFourier.AnnulusMatch
import Mathlib

/-! # From a nearly saturated Gram row to a triangular frame -/

open SQ SQ.Torus
open scoped InnerProductSpace

namespace Vortex.Rigidity
noncomputable section

variable {T : Torus}

def loss (u : State T) (a b : Label) := 6 - ∑ k ∈ six a b, q u k

-- The integer functional L takes the six distinct values ±N, ±2N, ±3N.
private lemma row_sum_six {a b : Label} (hf : Frame T a b) (f : Label → ℝ) :
    ∑ k ∈ six a b, f k =
      f a + (f (-a) + (f b + (f (-b) + (f (b-a) + f (a-b))))) := by
  have hd : 0 < det2 a b := by
    obtain ⟨r,hr,_,h₀,h₁⟩ := hf.oriented
    have h := T.crs_ak a b
    rw [h₀,h₁,(triRot r hr).area,triRot_N,Nat.cast_one,eq_div_iff T.N_neR,one_mul] at h
    rw [show det2 a b = T.N by exact_mod_cast h.symm]
    exact_mod_cast T.N_pos
  let L (k : Label) := det2 a k + 3 * det2 k b
  have ha : L a = 3 * det2 a b := by simp [L, det2, mul_comm]
  have hb : L b = det2 a b := by simp [L, det2, mul_comm]
  have hn (k : Label) : L (-k) = -L k := by simp [L, det2]; ring
  have hs (k l : Label) : L (k-l) = L k - L l := by simp [L, det2]; ring
  rw [six, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_singleton]
  all_goals
    intro h
    have hm := Finset.mem_image_of_mem L h
    simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton, hn, hs, ha, hb] at hm
    omega

private lemma row_A_neg (u : State T) (k : Label) : ‖A u.u (-k)‖ = ‖A u.u k‖ := by
  rw [A_def, A_def, (rep u.phase).inner_U_right k, norm_inner_symm]

private lemma row_loss (u : State T) {a b : Label} (hf : Frame T a b) :
    loss u a b = 2 * ((1 - q u a) + (1 - q u b) + (1 - q u (b-a))) := by
  rw [loss, row_sum_six hf, show a-b = -(b-a) by abel]
  simp only [q, row_A_neg]
  ring

theorem loss_bounds (u : State T) {a b : Label} (hf : Frame T a b) :
    0 ≤ loss u a b ∧ (1-q u a)+(1-q u b) ≤ loss u a b := by
  rw [row_loss u hf]
  constructor <;> linarith only [(q_bounds u a).2, (q_bounds u b).2, (q_bounds u (b-a)).2]

section Gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u v w : E}

private lemma row_align (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖u - c • v‖^2 = 2 * (1 - ‖⟪u,v⟫_ℂ‖) := by
  let z := ⟪u,v⟫_ℂ
  let c := (Complex.exp (z.arg * Complex.I))⁻¹
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one]
  have he : c * ⟪u,v⟫_ℂ = (‖z‖ : ℂ) := by
    change (Complex.exp (z.arg * Complex.I))⁻¹ * z = _
    rw [inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _), mul_comm, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨c,hc,?_⟩
  rw [norm_sub_sq (𝕜 := ℂ), hu, norm_smul, hc, hv, inner_smul_right, he]
  change 1 ^ 2 - 2 * ‖z‖ + (1 * 1) ^ 2 = 2 * (1 - ‖z‖)
  ring

-- Align both vectors with the same unit vector before applying the triangle inequality.
private lemma row_gram (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    1 - ‖⟪v,w⟫_ℂ‖^2 ≤ 4 * ((1 - ‖⟪u,v⟫_ℂ‖) + (1 - ‖⟪u,w⟫_ℂ‖)) := by
  obtain ⟨c,hc,hcv⟩ := row_align hu hv
  obtain ⟨d,hd,hdw⟩ := row_align hu hw
  have ht := dist_triangle_left (c • v) (d • w) u
  simp only [dist_eq_norm] at ht
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans add_sq_le
  rw [hcv, hdw, norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, hc, hd, hv, hw] at hsq
  have he : ‖⟪c • v,d • w⟫_ℂ‖ = ‖⟪v,w⟫_ℂ‖ := by
    rw [inner_smul_left, inner_smul_right, norm_mul, Complex.norm_conj, hc, norm_mul, hd,
      one_mul, one_mul]
  linarith only [hsq, (RCLike.re_le_norm _).trans_eq he, sq_nonneg (1 - ‖⟪v,w⟫_ℂ‖)]

end Gram

-- The translations by b-a and b differ by the translation by a up to a unit phase.
private lemma row_loss_le (u : State T) {a b : Label} (hf : Frame T a b) :
    loss u a b ≤ 12 * ((1 - ‖A u.u (b-a)‖) + (1 - ‖A u.u b‖)) := by
  let R := rep u.phase
  have hunit (k : Label) : ‖R.U k u.u‖ = 1 := by rw [R.norm_U, u.unit]
  have hg := row_gram u.unit (hunit (b-a)) (hunit b)
  have he : ‖⟪R.U (b-a) u.u, R.U b u.u⟫_ℂ‖ = ‖A u.u a‖ := by
    have hi := R.inner_U (-(b-a)) (R.U (b-a) u.u) (R.U b u.u)
    rw [R.U_neg_U, R.U_mul, inner_smul_right, show -(b-a)+b = a by abel] at hi
    refine (congrArg (fun z : ℂ => ‖z‖) hi.symm).trans ?_
    rw [norm_mul, norm_ph, one_mul, A_def]
  rw [he] at hg
  change 1 - q u a ≤ 4 * ((1 - ‖A u.u (b-a)‖) + (1 - ‖A u.u b‖)) at hg
  have hsq (k : Label) : 1 - q u k ≤ 2 * (1 - ‖A u.u k‖) := by
    rw [q]
    linarith only [sq_nonneg (1 - ‖A u.u k‖)]
  rw [row_loss u hf]
  linarith only [hg, hsq b, hsq (b-a)]

theorem frame_row (u : State T) (hc : Compatible T) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hmin : Separated T s) {x : Label} (hx : |rad T x - 1| ≤ s^2/1000)
    (S : Finset Label) (hS : ∀ y ∈ S, |rad T y - 1| ≤ s^2/1000)
    (hnear : ∀ y ∈ S, y ≠ x → y ≠ -x →
      ∃ n : ℤ, (n = 1 ∨ 3 ≤ n) ∧ |rad T (y-x) - n| ≤ s^2/1000)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (hrow : 6 - d ≤ ∑ y ∈ S, ‖A u.u (y-x)‖) :
    ∃ a b : Label, Frame T a b ∧ loss u a b ≤ 100*d := by
  have hle (k : Label) : ‖A u.u k‖ ≤ 1 := (norm_A_le u.u k).trans_eq u.mass_one
  obtain ⟨y,hy,hyx,hyn⟩ : ∃ y ∈ S, y ≠ x ∧ y ≠ -x := by
    by_contra! h
    have hsub : S ⊆ ({x,-x} : Finset Label) := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (h y hy)
    have hcard : (S.card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
    have hsum : ∑ y ∈ S, ‖A u.u (y-x)‖ ≤ (S.card : ℝ) := by
      simpa using S.sum_le_card_nsmul (fun y => ‖A u.u (y-x)‖) 1 (fun _ _ => hle _)
    linarith only [hrow, hd', hcard, hsum]
  have hm (z : Label) (hz : z ∈ S) (hzx : z ≠ x) (hzn : z ≠ -x) :
      rad T x = 1 ∧ (T.ak z = triTau * T.ak x ∨ T.ak z = -(triTau * T.ak x) ∨
        T.ak z = triTau * T.ak x - T.ak x ∨ T.ak z = T.ak x - triTau * T.ak x) := by
    obtain ⟨n,hn,he⟩ := hnear z hz hzx hzn
    exact annulus_match hc hs hs' (flux_bound hc hmin hs) hmin hx (hS z hz) hzx hzn hn he
  have hneg (k : Label) : T.ak (-k) = -T.ak k := by rw [ak, ak, lat_neg, neg_div]
  obtain ⟨hr,hor⟩ := hm y hy hyx hyn
  obtain ⟨b,hb⟩ : ∃ b : Label, T.ak b = triTau * T.ak x := by
    rcases hor with h | h | h | h
    · exact ⟨y,h⟩
    · exact ⟨-y,by rw [hneg, h, neg_neg]⟩
    · exact ⟨y+x,by rw [ak_add, h, sub_add_cancel]⟩
    · exact ⟨x-y,by rw [ak_sub, h, sub_sub_cancel]⟩
  have hf : Frame T x b := ⟨hr,hb⟩
  have hsub : S ⊆ six x b := by
    intro z hz
    simp only [six, Finset.mem_insert, Finset.mem_singleton]
    refine or_iff_not_imp_left.mpr fun hzx => or_iff_not_imp_left.mpr fun hzn => ?_
    have h := (hm z hz hzx hzn).2
    rw [← hb, ← hneg, ← ak_sub, ← ak_sub] at h
    simpa only [(ak_inj T).eq_iff] using h
  -- Complete the row by nonnegative entries. Only b and x-b need to be retained.
  have hfull : 6 - d ≤ ∑ z ∈ six x b, ‖A u.u (z-x)‖ :=
    hrow.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _)
  rw [row_sum_six hf, show x-b-x = -b by abel, row_A_neg u b] at hfull
  have hsmall : (1 - ‖A u.u (b-x)‖) + (1 - ‖A u.u b‖) ≤ d := by
    linarith only [hfull, hle (x-x), hle (-x-x), hle (-b-x), hle (b-x-x)]
  exact ⟨x,b,hf,by linarith only [row_loss_le u hf, hsmall, hd]⟩

end
end Vortex.Rigidity

