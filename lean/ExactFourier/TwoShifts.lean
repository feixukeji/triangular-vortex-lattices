import ExactFourier.Interlaced
import Mathlib

/-! # Two shifts at the shortest length (Yu, §8.3, (26)) -/

open SQ SQ.Torus

namespace Vortex
noncomputable section

set_option maxHeartbeats 600000

/- In coordinates in which the two generators are `1` and `triTau`, these
are twice the linear terms in the two squared-radius polynomials. -/
private def shiftProj (w : ℂ) : ℂ →+ ℝ where
  toFun z := 4 * (w.re * z.re + w.im * z.im)
  map_zero' := by simp
  map_add' z u := by simp only [Complex.add_re, Complex.add_im]; ring

private lemma shiftProj_apply (w z : ℂ) :
    shiftProj w z = 4 * (w.re * z.re + w.im * z.im) := rfl

private lemma shiftProj_bad {s : ℝ} {z w : ℂ} (hw : ‖w‖ = 1)
    (hz : |‖z‖ ^ 2 - 1| ≤ s / 1000)
    (hbad : ¬ ((∀ n : ℤ, s / 1000 ≤ |‖z + w‖ ^ 2 - n|) ∧
      (∀ n : ℤ, s / 1000 ≤ |‖z + w + w‖ ^ 2 - n|))) :
    ∃ k : ℤ, |shiftProj w z - k| ≤ s / 250 := by
  have h₁ : ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + shiftProj w z / 2 + ‖w‖ ^ 2 := by
    simp only [shiftProj_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im]
    ring
  have h₂ : ‖z + w + w‖ ^ 2 = ‖z‖ ^ 2 + shiftProj w z + 4 * ‖w‖ ^ 2 := by
    simp only [shiftProj_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im]
    ring
  rw [hw, one_pow] at h₁ h₂
  by_cases h : ∀ n : ℤ, s / 1000 ≤ |‖z + w‖ ^ 2 - n|
  · obtain ⟨n, hn⟩ := not_forall.mp (fun h' => hbad ⟨h, h'⟩)
    refine ⟨n - 5, ?_⟩
    push_cast
    rw [abs_le]
    constructor <;> linarith only [h₂, abs_le.mp hz, abs_lt.mp (lt_of_not_ge hn)]
  · obtain ⟨n, hn⟩ := not_forall.mp h
    refine ⟨2 * (n - 2), ?_⟩
    push_cast
    rw [abs_le]
    constructor <;> linarith only [h₁, abs_le.mp hz, abs_lt.mp (lt_of_not_ge hn)]

private def shiftForm (p q : ℝ) : ℝ := p ^ 2 - p * q + q ^ 2

private lemma shiftForm_proj (z : ℂ) :
    shiftForm (shiftProj 1 z) (shiftProj triTau z) = 12 * ‖z‖ ^ 2 := by
  norm_num [shiftForm, shiftProj_apply, triTau, Complex.sq_norm, Complex.normSq_apply]
  linear_combination 16 * z.im ^ 2 * triBeta_sq

private lemma shiftForm_nonneg (p q : ℝ) : 0 ≤ shiftForm p q := by
  unfold shiftForm
  linarith only [sq_nonneg p, sq_nonneg q, sq_nonneg (p - q)]

private lemma shiftForm_error {p q r : ℝ} (hp : |p| ≤ r) (hq : |q| ≤ r) :
    shiftForm p q ≤ 3 * r ^ 2 := by
  unfold shiftForm
  linarith only [sq_le_sq' (abs_le.mp hp).1 (abs_le.mp hp).2,
    sq_le_sq' (abs_le.mp hq).1 (abs_le.mp hq).2, sq_nonneg (p + q)]

/-- Apply positivity to the projection pair plus and minus 100 times its
rounding error. This controls the mixed term and isolates the integer 12. -/
private lemma shiftForm_round {s p q : ℝ} {k l : ℤ} (hs : 0 < s) (hs' : s ≤ 1)
    (hx : |shiftForm p q - 12| ≤ 12 * s / 1000)
    (he : shiftForm (p - k) (q - l) ≤ 3 * (s / 250) ^ 2) :
    k ^ 2 - k * l + l ^ 2 = 12 := by
  have hlo := shiftForm_nonneg (p - 100 * (p - k)) (q - 100 * (q - l))
  have hhi := shiftForm_nonneg (p + 100 * (p - k)) (q + 100 * (q - l))
  have hs₂ : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs'
  have h : 11 < shiftForm k l ∧ shiftForm k l < 13 := by
    unfold shiftForm at *
    constructor
    · linarith only [hlo, abs_le.mp hx, he, hs', hs₂]
    · linarith only [hhi, abs_le.mp hx, he, hs', hs₂]
  unfold shiftForm at h
  have hi : 11 < k ^ 2 - k * l + l ^ 2 ∧ k ^ 2 - k * l + l ^ 2 < 13 := by
    exact_mod_cast h
  omega

private lemma shiftForm_labels {f : Label →+ ℂ} {a b : Label}
    (ha : f a = 1) (hb : f b = triTau) {k l : ℤ} (h : k ^ 2 - k * l + l ^ 2 = 12) :
    ∃ y ∈ ({a, -a, b, -b, b-a, a-b} : Finset Label),
      shiftProj 1 (f y) = k ∧ shiftProj triTau (f y) = l := by
  have hk : -4 ≤ k ∧ k ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg (2 * l - k)]
  have hl : -4 ≤ l ∧ l ≤ 4 := by
    constructor <;> nlinarith [sq_nonneg (2 * k - l)]
  have ht : shiftProj triTau triTau = 4 := by
    norm_num [shiftProj_apply, triTau]
    nlinarith [triBeta_sq]
  simp only [Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left, map_neg,
    map_sub, ha, hb, ht]
  norm_num [shiftProj_apply, triTau]
  obtain ⟨hk₁, hk₂⟩ := hk
  obtain ⟨hl₁, hl₂⟩ := hl
  interval_cases k <;> interval_cases l <;> norm_num at h <;> norm_num

/-- A single generator works for both the first and the second shift. -/
theorem two_shifts {T : Torus} {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hmin : ∀ k : Label, k ≠ 0 → s ≤ Real.sqrt triBeta * ‖T.ak k‖)
    {a b x : Label} (ha : triBeta * sk T a = 1) (hb : T.ak b = triTau * T.ak a)
    (hx : |triBeta * sk T x - 1| ≤ s / 1000)
    (hoff : x ∉ ({a,-a,b,-b,b-a,a-b} : Finset Label)) :
    ∃ j ∈ ({a,b} : Finset Label),
      (∀ n : ℤ, s / 1000 ≤ |triBeta * sk T (x+j) - n|) ∧
      (∀ n : ℤ, s / 1000 ≤ |triBeta * sk T (x+j+j) - n|) := by
  have h₀ : T.ak a ≠ 0 := by
    intro h
    simp [sk, h] at ha
  let f : Label →+ ℂ :=
    { toFun k := T.ak k / T.ak a
      map_zero' := by rw [ak_zero, zero_div]
      map_add' := fun i j => by rw [ak_add, add_div] }
  have hf (k : Label) : triBeta * sk T k = ‖f k‖ ^ 2 := by
    change triBeta * ‖T.ak k‖ ^ 2 = ‖T.ak k / T.ak a‖ ^ 2
    rw [norm_div, div_pow, eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr h₀)),
      mul_right_comm, ← sk, ha, one_mul]
  have hfa : f a = 1 := div_self h₀
  have hfb : f b = triTau := by
    change T.ak b / T.ak a = _
    rw [hb, mul_div_cancel_right₀ _ h₀]
  rw [hf] at hx
  simp only [hf, map_add]
  by_contra hbad
  obtain ⟨k, hk⟩ := shiftProj_bad (w := 1) norm_one hx (by
    rw [← hfa]
    exact fun h => hbad ⟨a, by simp, h⟩)
  obtain ⟨l, hl⟩ := shiftProj_bad triTau_norm hx (by
    rw [← hfb]
    exact fun h => hbad ⟨b, by simp, h⟩)
  have he := shiftForm_error hk hl
  have hkl := shiftForm_round hs hs' (by
    rw [shiftForm_proj, abs_le]
    constructor <;> linarith only [abs_le.mp hx]) he
  obtain ⟨y, hy, hky, hly⟩ := shiftForm_labels hfa hfb hkl
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (fun h => hoff (h.symm ▸ hy))
  have hsep := pow_le_pow_left₀ hs.le (hmin (x - y) hxy) 2
  rw [mul_pow, Real.sq_sqrt triBeta_pos.le, ← sk, hf, map_sub] at hsep
  have hd := shiftForm_proj (f x - f y)
  rw [map_sub, map_sub, hky, hly] at hd
  linarith only [hsep, he, hd, sq_pos_of_pos hs]

end
end Vortex
