import ExactFourier.Interlaced
import Mathlib

/-! # Exact matches in a thin triangular annulus (Yu, §8.1, (21)) -/

open SQ SQ.Torus
open scoped ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 600000

private lemma match_ak_sub (T : Torus) (x y : Label) :
    T.ak (x - y) = T.ak x - T.ak y := by
  rw [sub_eq_add_neg, ak_add, ak, ak, ak, lat_neg, neg_div, sub_eq_add_neg]

/-- Both points, after multiplication by `N`, lie in the same triangular lattice.
The normalized squared distance there is an integer. -/
private lemma match_turn {T : Torus} (hc : Compatible T) {s : ℝ}
    (hN : T.N * s^2 ≤ (1 : ℝ)) {x y : Label}
    (h : triBeta * ‖T.ak y - triTau * T.ak x‖^2 < (s^2)^2) :
    T.ak y = triTau * T.ak x := by
  obtain ⟨r, hr, hl⟩ := hc
  obtain ⟨i, hi⟩ := hl x
  obtain ⟨j, hj⟩ := hl y
  let k : Label := j - ![-i 1, i 0 + i 1]
  have hk : (triRot r hr).lat k = (T.N : ℂ) * (T.ak y - triTau * T.ak x) := by
    rw [mul_sub, mul_left_comm (T.N : ℂ) triTau, ak, ak, mul_div_cancel₀ _ T.N_ne,
      mul_div_cancel₀ _ T.N_ne, hi, hj, triTau_lat]
    unfold k
    rw [sub_eq_add_neg, lat_add, lat_neg, sub_eq_add_neg]
  have hint : (T.N : ℝ)^2 * (triBeta * ‖T.ak y - triTau * T.ak x‖^2) = (eisNorm k : ℝ) := by
    rw [← triRot_shell r hr, hk, norm_mul, Complex.norm_natCast, mul_pow, mul_left_comm]
  have hlt : (eisNorm k : ℝ) < 1 := by
    rw [← hint]
    refine (mul_lt_mul_of_pos_left h (sq_pos_of_ne_zero T.N_neR)).trans_le ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hN
  by_contra hne
  have hpos := mul_pos (sq_pos_of_ne_zero T.N_neR)
    (mul_pos triBeta_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2))
  rw [hint] at hpos
  have hl : 0 < eisNorm k := by exact_mod_cast hpos
  have hu : eisNorm k < 1 := by exact_mod_cast hlt
  omega

/-- Once the turn is exact, the area gives a finer denominator for the radius. -/
private lemma match_radius {T : Torus} {s : ℝ} (hN : T.N * s^2 ≤ (1 : ℝ)) {x y : Label}
    (hx : |triBeta * sk T x - 1| ≤ s^2 / 1000) (ht : T.ak y = triTau * T.ak x) :
    triBeta * sk T x = 1 := by
  have hd : triBeta * sk T x = (det2 x y : ℝ) / T.N := by
    rw [← crs_ak, ht, sk]
    simp [crs, triTau, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hlt : |(det2 x y : ℝ) - T.N| < 1 := by
    have hN' : 0 ≤ (T.N : ℝ) := Nat.cast_nonneg _
    rw [← (eq_div_iff T.N_neR).mp hd, ← sub_one_mul, abs_mul, abs_of_nonneg hN']
    linarith only [hN, mul_le_mul_of_nonneg_right hx hN']
  have hz : |det2 x y - (T.N : ℤ)| < 1 := by exact_mod_cast hlt
  rw [abs_lt] at hz
  rw [hd, show det2 x y = (T.N : ℤ) by omega, Int.cast_natCast, div_self T.N_neR]

/-- The two equilateral completions have residuals `y - τx` and `x - y - τx`
(up to sign). Their product eliminates the choice of orientation. -/
private lemma match_product (x y : ℂ) :
    2 * ((triBeta * ‖y - triTau * x‖^2) * (triBeta * ‖x - y - triTau * x‖^2)) =
      (triBeta * ‖x‖^2 - triBeta * ‖y‖^2)^2 +
      (triBeta * ‖y‖^2 - triBeta * ‖y - x‖^2)^2 +
      (triBeta * ‖y - x‖^2 - triBeta * ‖x‖^2)^2 := by
  have h : (y - triTau * x) * (x - y - triTau * x) = x * y - x^2 - y^2 := by
    linear_combination x^2 * triTau_sq
  rw [mul_mul_mul_comm triBeta, ← mul_pow, ← norm_mul, h]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]
  ring

private lemma match_sum (x y : ℂ) :
    triBeta * ‖y - triTau * x‖^2 + triBeta * ‖x - y - triTau * x‖^2 =
      triBeta * ‖x‖^2 + triBeta * ‖y‖^2 + triBeta * ‖y - x‖^2 := by
  have h : (conj (triTau * x) * x).re = ‖x‖^2 / 2 := by
    rw [map_mul, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    simp [triTau]
    ring
  rw [SQ.norm_sq_sub y, SQ.norm_sq_sub (x - y), mul_sub, Complex.sub_re, h,
    norm_sub_rev x y, norm_mul, triTau_norm]
  ring

private lemma match_small {s P Q U D E : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hp : |P - 1| ≤ s^2 / 1000) (hq : |Q - 1| ≤ s^2 / 1000)
    (hu : |U - 1| ≤ 5 * (s^2 / 1000)) (hu' : 0 < U)
    (hsum : D + E = P + Q + U)
    (hprod : 2 * (D * E) = (P - Q)^2 + (Q - U)^2 + (U - P)^2) :
    D < (s^2)^2 ∨ E < (s^2)^2 := by
  rw [abs_le] at hp hq hu
  have hpq : (P - Q)^2 ≤ (2 * (s^2 / 1000))^2 := sq_le_sq' (by linarith) (by linarith)
  have hqu : (Q - U)^2 ≤ (6 * (s^2 / 1000))^2 := sq_le_sq' (by linarith) (by linarith)
  have hup : (U - P)^2 ≤ (6 * (s^2 / 1000))^2 := sq_le_sq' (by linarith) (by linarith)
  have hlt : 2 * (D * E) < (s^2)^2 := by
    linarith only [hprod, hpq, hqu, hup, pow_pos hs 4]
  have hle : 1 ≤ D + E := by
    linarith only [hsum, hp, hq, hu', pow_le_one₀ hs.le hs' (n := 2)]
  by_contra! h
  linarith only [hlt, mul_le_mul_of_nonneg_right hle (sq_nonneg (s^2)),
    mul_le_mul_of_nonneg_right h.1 ((sq_nonneg _).trans h.2),
    mul_le_mul_of_nonneg_right h.2 ((sq_nonneg _).trans h.1)]

private lemma match_unit {T : Torus} (hc : Compatible T) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hN : T.N * s^2 ≤ (1 : ℝ)) {x y : Label}
    (hx : |triBeta * sk T x - 1| ≤ s^2 / 1000)
    (hy : |triBeta * sk T y - 1| ≤ s^2 / 1000) (hne : y ≠ x)
    (hd : |triBeta * sk T (y - x) - 1| ≤ 5 * (s^2 / 1000)) :
    triBeta * sk T x = 1 ∧
      (T.ak y = triTau * T.ak x ∨ T.ak y = T.ak x - triTau * T.ak x) := by
  have hu := mul_pos triBeta_pos (sk_pos T (sub_ne_zero.mpr hne))
  rw [sk, match_ak_sub] at hd hu
  rcases match_small hs hs' hx hy hd hu (match_sum (T.ak x) (T.ak y))
      (match_product (T.ak x) (T.ak y)) with h | h
  · have ht := match_turn hc hN h
    exact ⟨match_radius hN hx ht, Or.inl ht⟩
  · rw [← match_ak_sub] at h
    have ht := match_turn hc hN h
    refine ⟨match_radius hN hx ht, Or.inr ?_⟩
    rw [match_ak_sub] at ht
    rw [← ht, sub_sub_cancel]

/-- Yu (21) without an angular restriction: both signs and both orientations occur. -/
theorem annulus_match {T : Torus} (hc : Compatible T) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hN : T.N * s^2 ≤ (1 : ℝ))
    (hmin : ∀ k : Label, k ≠ 0 → s ≤ Real.sqrt triBeta * ‖T.ak k‖)
    {x y : Label} (hx : |triBeta * sk T x - 1| ≤ s^2 / 1000)
    (hy : |triBeta * sk T y - 1| ≤ s^2 / 1000) (hne : y ≠ x) (hne' : y ≠ -x)
    {n : ℤ} (hn : n = 1 ∨ 3 ≤ n) (hd : |triBeta * sk T (y-x) - n| ≤ s^2 / 1000) :
    triBeta * sk T x = 1 ∧ (T.ak y = triTau * T.ak x ∨ T.ak y = -(triTau * T.ak x) ∨
      T.ak y = triTau * T.ak x - T.ak x ∨ T.ak y = T.ak x - triTau * T.ak x) := by
  rcases hn with rfl | hn
  · rw [Int.cast_one] at hd
    obtain ⟨he, ht⟩ := match_unit hc hs hs' hN hx hy hne (hd.trans (by linarith [sq_nonneg s]))
    exact ⟨he, ht.imp_right fun h => Or.inr (Or.inr h)⟩
  have hp : triBeta * sk T (y + x) + triBeta * sk T (y - x) =
      2 * (triBeta * sk T y + triBeta * sk T x) := by
    simp only [sk, ak_add, match_ak_sub]
    linear_combination triBeta * parallelogram_law_with_norm ℝ (T.ak y) (T.ak x)
  -- A node at least four would force `y + x` inside the separation radius.
  have hm := pow_le_pow_left₀ hs.le (hmin (y + x) (mt add_eq_zero_iff_eq_neg.mp hne')) 2
  rw [mul_pow, Real.sq_sqrt triBeta_pos.le, ← sk] at hm
  rw [abs_le] at hd
  have hn3 : n = 3 := by
    have hlt : (n : ℝ) < 4 := by
      linarith only [hp, hm, hd, abs_le.mp hx, abs_le.mp hy, pow_pos hs 2]
    have : n < 4 := by exact_mod_cast hlt
    omega
  rw [hn3] at hd
  norm_num at hd
  have hneg (k : Label) : T.ak (-k) = -T.ak k := by rw [ak, ak, lat_neg, neg_div]
  have hy' : sk T (-y) = sk T y := by rw [sk, hneg, norm_neg, sk]
  have hu : |triBeta * sk T (-y - x) - 1| ≤ 5 * (s^2 / 1000) := by
    rw [show -y - x = -(y + x) by abel, sk, hneg, norm_neg, ← sk, abs_le]
    constructor <;> linarith only [hp, hd, abs_le.mp hx, abs_le.mp hy]
  obtain ⟨he, ht⟩ := match_unit hc hs hs' hN hx (by rw [hy']; exact hy)
    (mt neg_eq_iff_eq_neg.mp hne') hu
  rw [hneg] at ht
  refine ⟨he, Or.inr ?_⟩
  exact ht.imp neg_eq_iff_eq_neg.mp fun h => Or.inl (by rw [neg_eq_iff_eq_neg.mp h, neg_sub])

end
end Vortex

