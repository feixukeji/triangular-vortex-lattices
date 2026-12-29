import ExactFourier.GramBound
import ExactFourier.LocalSums
import Vortex.Weights

/-! # Bessel estimates on disks and thin annuli -/
noncomputable section
open SQ SQ.Torus Finset
open TriangularVortexLattices.ExactCertificates
open scoped Real InnerProductSpace Classical
namespace Vortex.Rigidity
set_option maxHeartbeats 1500000
variable {T : Torus} {s w : ℝ}

theorem orbit_bound {p : T.Phase} (u v : Sp p) (S : Finset Label)
    (P : Label → Prop) [DecidablePred P] (hsym : ∀ z, P (-z) ↔ P z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrow : ∀ x ∈ S, ∑ y ∈ S with P (y-x), ‖A v (y-x)‖ ≤ a)
    (herr : ∑ x ∈ S, ∑ y ∈ S, (if P (y-x) then 0 else ‖A v (y-x)‖^2) ≤ b^2) :
    ∑ x ∈ S, ‖⟪u,(rep p).U x v⟫_ℂ‖^2 ≤ ‖u‖^2 * (a+b) := by
  let g := fun x y => if P (y-x) then ‖A v (y-x)‖ else 0
  let e := fun x y => if P (y-x) then 0 else ‖A v (y-x)‖
  have hr (x) (hx : x ∈ S) : ∑ y ∈ S, g x y ≤ a := by
    simpa only [sum_filter,g] using hrow x hx
  apply le_trans (le_of_eq (b := ∑ x ∈ S, ‖⟪(rep p).U x v,u⟫_ℂ‖^2)
    (sum_congr rfl fun x _ => congrArg (· ^ 2) (norm_inner_symm _ _)))
  refine gram_bound S u (fun x => (rep p).U x v) g e ha hb ?_ ?_ ?_ hr ?_
  · intro x _ y _; unfold g; split <;> positivity
  · intro x _ y _
    unfold g
    rw [show x-y = -(y-x) by abel]
    simp only [hsym,overlap_neg]
  · intro x _ y _
    apply le_trans (le_of_eq (overlap_norm v x y))
    unfold g e
    split <;> simp
  · simpa only [e,ite_pow,zero_pow (by decide : 2 ≠ 0)] using herr

theorem bessel {p : T.Phase} (u v : Sp p) (S : Finset Label) {b : ℝ} (hb : 0 ≤ b)
    (herr : ∑ x ∈ S, ∑ y ∈ S, (if y-x = 0 then 0 else ‖A v (y-x)‖^2) ≤ b^2) :
    ∑ x ∈ S, ‖⟪u,(rep p).U x v⟫_ℂ‖^2 ≤ ‖u‖^2 * (‖v‖^2+b) := by
  apply orbit_bound u v S (· = 0) (by simp) (sq_nonneg _) hb _ herr
  intro x hx
  simp [sub_eq_zero,sum_filter,hx,A_zero,← norm_sq_eq_mass]

theorem far_sum (u : State T) (S : Finset Label) {r : ℝ} (hr : 0 < r)
    (hS : ∀ k ∈ S, k ≠ 0 ∧ rad T k ≤ 16 ∧ r ≤ integerDist nodes (rad T k)) :
    (∑ k ∈ S, q u k) * r^2 ≤ 10^15 * nodeGap u := by
  have hn := summable_mul_q u (summable_nodeWeight T)
  have hh := hn.sum_le_tsum S (fun k _ => mul_nonneg (nodeWeight_nonneg _) (q_bounds u k).1)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 10^15))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hne,hd,hd'⟩ := hS k hk
  have he : 1 ≤ 10^15 * G (17/50*beta) (sk T k) := by
    rw [G,Real.exp_neg,← div_eq_mul_inv,one_le_div (Real.exp_pos _)]
    have hp : π*(17/50*beta)*sk T k ≤ 24 := by
      rw [show π*(17/50*beta)*sk T k = π*(17/50)*rad T k by
        change π*(17/50*beta)*sk T k = π*(17/50)*(beta*sk T k)
        ring]
      nlinarith [Real.pi_lt_four,rad_nonneg T k]
    apply (Real.exp_le_exp.mpr hp).trans
    rw [show (24:ℝ) = (24:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 24).trans (by norm_num)
  rw [nodeWeight,ite_eq_right (sk_pos T hne).ne',← mul_assoc,← mul_assoc,mul_comm (q u k)]
  apply mul_le_mul_of_nonneg_right _ (q_bounds u k).1
  exact (pow_le_pow_left₀ hr.le hd' 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) he)

theorem short_q (u : State T) {z : Label} (hz : z ≠ 0) (hr : ‖pt T z‖ ≤ 1/2) :
    q u z ≤ 10^16 * nodeGap u := by
  have he : rad T z ≤ 1/4 := by
    rw [← pt_sq]
    nlinarith [norm_nonneg (pt T z)]
  obtain ⟨n,hn,hd,_⟩ := nearest_node (rad_nonneg T z)
  have hpos : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn.1)
  have hd' : 1/2 ≤ integerDist nodes (rad T z) := by
    rw [hd]
    linarith [neg_le_abs (rad T z - n)]
  have h := far_sum u {z} (by norm_num : 0 < (1:ℝ)/2) (by
    intro k hk; obtain rfl := mem_singleton.mp hk; exact ⟨hz,by linarith,hd'⟩)
  rw [sum_singleton] at h
  linarith [nodeGap_nonneg u]

theorem local_bessel (u : State T) (hs : 0 < s) (hs' : s ≤ 1) (hmin : Separated T s)
    (hsmall : 10^180 * nodeGap u ≤ s^4)
    (f : Sp u.phase) (D : Finset Label) (hD : ∀ x ∈ D, ‖pt T x‖ ≤ 4) :
    ∑ x ∈ D, ‖⟪f,(rep u.phase).U x u.u⟫_ℂ‖^2 ≤ 2000 * (2*‖f‖^2) := by
  refine local_cover (by positivity) ?_ D hD
  intro S hS
  have hc := card_local hs hs' hmin S (fun x hx y hy => (hS x hx y hy).trans (by norm_num))
  have her : ∑ x ∈ S, ∑ y ∈ S, (if y-x = 0 then 0 else ‖A u.u (y-x)‖^2) ≤ (1:ℝ)^2 := by
    calc
      _ ≤ ∑ _x ∈ S, ∑ _y ∈ S, 10^16 * nodeGap u := by
        refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
        split
        · exact mul_nonneg (by norm_num) (nodeGap_nonneg u)
        next h => exact short_q u h (by rw [pt_sub]; exact hS _ hy _ hx)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        have hp := pow_le_pow_left₀ (by positivity) hc 2
        have hm := mul_le_mul_of_nonneg_left hsmall (sq_nonneg (S.card:ℝ))
        nlinarith only [hp,hm,mul_nonneg (sq_nonneg (S.card:ℝ)) (nodeGap_nonneg u)]
  exact (bessel f u.u S zero_le_one her).trans_eq (by rw [u.unit]; ring)

theorem band_bessel (hs : 0 < s) (hw : 0 ≤ w) (hw' : w ≤ 1/100) (hmin : Separated T s)
    {p : T.Phase} (f g : Sp p) (S : Finset Label) (hS : ∀ x ∈ S, |rad T x - 1| ≤ w)
    {D : ℝ} (hf : ‖f‖^2 ≤ 2*D) (hg : ‖g‖^2 ≤ 2*D)
    (hd : D ≤ 1/10^50) (hwidth : w^2*D ≤ s^4/10^40)
    (hloc : ∀ V : Finset Label, (∀ z ∈ V, ‖pt T z‖ ≤ 3) → ∑ z ∈ V, ‖A f z‖^2 ≤ 10^5*D) :
    ∑ x ∈ S, ‖⟪g,(rep p).U x f⟫_ℂ‖^2 ≤ D/1000 := by
  have hD : 0 ≤ D := by linarith [sq_nonneg ‖f‖]
  let F := fun z : Label => if z = 0 then (0:ℝ) else ‖A f z‖^2
  have he := difference_bound hs hw hw' hmin S hS F (by simp [F])
    (fun z => by unfold F; split <;> positivity)
    (C := 10^5*D) (fun V hV => (sum_le_sum (fun z _ => by
      show F z ≤ ‖A f z‖^2
      unfold F; split <;> [exact sq_nonneg _;exact le_rfl])).trans (hloc V hV))
  have hb : 100000 * (1+w/s^2)^2 * (10^5*D) ≤ (1/10000:ℝ)^2 := by
    have hx : (w/s^2)^2 * D ≤ 1/10^40 := by
      rw [div_pow,← pow_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith
    nlinarith only [hx,hd,mul_nonneg (sq_nonneg (1 - w/s^2)) hD]
  have h := bessel g f S (by norm_num : 0 ≤ (1:ℝ)/10000) (he.trans hb)
  apply h.trans
  exact (mul_le_mul hg (by linarith : ‖f‖^2 + 1/10000 ≤ 1/2000) (by positivity)
    (by positivity)).trans_eq (by ring)

end Vortex.Rigidity
end
