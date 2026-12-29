import ExactFourier.Attainment
import Mathlib.Algebra.Order.Round

/-!
# Rigidity for integral shell spectra at one flux

We use two-dimensional reduction. Choose a shortest period that occurs in
a unimodular pair and reduce its companion by subtracting the nearest
multiple. The determinant identity forces both lengths and the angle.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate
noncomputable section
namespace Vortex
set_option maxHeartbeats 600000
variable {T : Torus}

private lemma norm_positive_area {a b : ℂ} (h : crs a b = 1) : 0 < ‖a‖ ^ 2 := by
  have hn : a ≠ 0 := by intro e; simp [e, crs] at h
  exact pow_pos (norm_pos_iff.mpr hn) _

private lemma shear (a b : ℂ) (n : ℤ) :
    conj a * (b + ↑n * a) = conj a * b + ↑n * ((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_add, mul_left_comm (conj a) (n : ℂ), Complex.conj_mul']
  push_cast
  rfl

private lemma shear_area (a b : ℂ) (n : ℤ) : crs a (b + n * a) = crs a b := by
  unfold crs
  rw [shear, Complex.add_im, Complex.mul_im (n : ℂ), Complex.ofReal_im, Complex.intCast_im]
  ring

private theorem reduced_pair (hN : T.N = 1)
    (hint : ∀ k, ∃ n : ℤ, triBeta * ‖T.lat k‖ ^ 2 = (n : ℝ)) :
    ∃ k l, crs (T.lat k) (T.lat l) = 1 ∧
      ‖T.lat k‖ ^ 2 ≤ ‖T.lat l‖ ^ 2 ∧
      |(conj (T.lat k) * T.lat l).re| ≤ ‖T.lat k‖ ^ 2 / 2 ∧
      1 ≤ triBeta * ‖T.lat k‖ ^ 2 := by
  classical
  have hpos : 0 < triBeta := triBeta_pos
  let P (n : ℕ) := ∃ a b, crs (T.lat a) (T.lat b) = 1 ∧ triBeta * ‖T.lat a‖ ^ 2 = (n : ℝ)
  have ex (a b : Label) (he : crs (T.lat a) (T.lat b) = 1) :
      ∃ m, P m ∧ triBeta * ‖T.lat a‖ ^ 2 = (m : ℝ) := by
    obtain ⟨n,hn⟩ := hint a
    have hp : (0 : ℝ) < n := hn ▸ mul_pos hpos (norm_positive_area he)
    have hh : 0 ≤ n := by exact_mod_cast hp.le
    have en : triBeta * ‖T.lat a‖ ^ 2 = (n.toNat : ℝ) := by
      rw [hn]
      exact_mod_cast (Int.toNat_of_nonneg hh).symm
    exact ⟨n.toNat,⟨a,b,he,en⟩,en⟩
  have hex : ∃ n, P n := by
    obtain ⟨m,hm,_⟩ := ex ![1,0] ![0,1] (by rw [crs_lat, hN]; simp [det2])
    exact ⟨m,hm⟩
  obtain ⟨k,j,hkj,hn⟩ := Nat.find_spec hex
  have ha := norm_positive_area hkj
  let x := (conj (T.lat k) * T.lat j).re / ‖T.lat k‖ ^ 2
  let l := j + (-round x) • k
  have hl : T.lat l = T.lat j + ↑(-round x) * T.lat k := by rw [show l = _ from rfl, lat_add, lat_zsmul]
  have hc : crs (T.lat k) (T.lat l) = 1 := by rw [hl, shear_area, hkj]
  refine ⟨k,l,hc,?_,?_,?_⟩
  · obtain ⟨m,hm,em⟩ := ex l (-k) (by rw [lat_neg, crs_antisymm]; simp [crs] at hc ⊢; linarith)
    apply le_of_mul_le_mul_left _ hpos
    rw [hn, em]
    exact_mod_cast Nat.find_min' hex hm
  · rw [hl, shear, Complex.add_re, Complex.mul_re ((↑(-round x)) : ℂ),
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.intCast_re, Int.cast_neg]
    have hx := mul_le_mul_of_nonneg_right (abs_sub_round x) ha.le
    rw [← abs_of_pos ha] at hx
    have hh : |(x - round x) * ‖T.lat k‖ ^ 2| ≤ 1 / 2 * ‖T.lat k‖ ^ 2 := by
      rw [abs_mul]
      simpa only [abs_of_pos ha] using hx
    rw [sub_mul, show x * ‖T.lat k‖ ^ 2 = (conj (T.lat k) * T.lat j).re from
      div_mul_cancel₀ _ ha.ne'] at hh
    rw [neg_mul, ← sub_eq_add_neg]
    exact hh.trans_eq (by ring)
  · rw [hn]
    have hp : (0 : ℝ) < Nat.find hex := hn ▸ mul_pos hpos ha
    have h : 0 < Nat.find hex := by exact_mod_cast hp
    exact_mod_cast h

private lemma reduced_area {a b : ℂ} (h : crs a b = 1)
    (hmin : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2) (hd : |(conj a * b).re| ≤ ‖a‖ ^ 2 / 2)
    (hl : 1 ≤ triBeta * ‖a‖ ^ 2) :
    triBeta * ‖a‖ ^ 2 = 1 ∧ (conj a * b).re ^ 2 = (‖a‖ ^ 2 / 2) ^ 2 := by
  have he := Complex.sq_norm_sub_sq_re (conj a * b)
  rw [norm_mul, Complex.norm_conj, mul_pow, show (conj a * b).im = 1 from h] at he
  have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hd'
  have h₁ := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖a‖)
  have h₂ : (triBeta * ‖a‖ ^ 2) ^ 2 = 3 / 4 * (‖a‖ ^ 2) ^ 2 := by
    rw [mul_pow, triBeta_sq]
  have h₃ := pow_le_pow_left₀ zero_le_one hl 2
  constructor <;> nlinarith

private lemma equilateral {a b : ℂ} (h : crs a b = 1)
    (ha : triBeta * ‖a‖ ^ 2 = 1) (hd : (conj a * b).re ^ 2 = (‖a‖ ^ 2 / 2) ^ 2) :
    ∃ n : ℤ, b + n * a = a * triTau := by
  obtain ⟨n,hn⟩ : ∃ n : ℤ, (conj a * (b + n * a)).re = ‖a‖ ^ 2 / 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with he | he
    · exact ⟨0, by simpa using he⟩
    · refine ⟨1,?_⟩
      rw [shear, Int.cast_one, one_mul, Complex.add_re, Complex.ofReal_re, he]
      ring
  have hc := shear_area a b n
  refine ⟨n,mul_left_cancel₀ (show conj a ≠ 0 by
    intro e
    have : a = 0 := by simpa using congrArg (starRingEnd ℂ) e
    simp [this, crs] at h) ?_⟩
  rw [← mul_assoc (conj a) a, Complex.conj_mul']
  have eq : ((‖a‖ : ℂ) ^ 2) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [eq]
  apply Complex.ext
  · rw [hn]
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    simp [triTau]
    <;> ring
  · change crs a (b + n * a) = _
    rw [hc,h]
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    simp [triTau]
    linarith

theorem unit_integral_subperiod (hN : T.N = 1)
    (hint : ∀ k, ∃ n : ℤ, triBeta * ‖T.lat k‖ ^ 2 = (n : ℝ)) :
    ∃ (r : ℂ) (hr : ‖r‖ = 1), (triRot r hr).Subperiod T := by
  obtain ⟨k,l,h,hmin,hd,hl⟩ := reduced_pair hN hint
  obtain ⟨ha,he⟩ := reduced_area h hmin hd hl
  obtain ⟨n,hn⟩ := equilateral h ha he
  let r := T.lat k / (triLength : ℂ)
  have hlen : 0 < triLength := inv_pos.mpr (Real.sqrt_pos.mpr triBeta_pos)
  have heq : ‖T.lat k‖ = triLength := by
    apply (sq_eq_sq₀ (norm_nonneg _) hlen.le).mp
    rw [triLength_sq, eq_div_iff triBeta_pos.ne', mul_comm,ha]
  have hr : ‖r‖ = 1 := by
    unfold r
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlen, heq, div_self hlen.ne']
  have h₀ : r * triBasis 0 = T.lat k := by
    rw [triBasis_zero]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hlen.ne')
  have h₁ : r * triBasis 1 = T.lat (l + n • k) := by
    rw [triBasis_one, ← mul_assoc, ← triBasis_zero, h₀, lat_add, lat_zsmul, hn]
  refine ⟨r,hr,fun j => ⟨(j 0) • k + (j 1) • (l + n • k), ?_⟩⟩
  rw [triRot_lat, lat_add, lat_zsmul, lat_zsmul, ← h₁, ← h₀]
  change r * ((j 0 : ℂ) * triBasis 0 + (j 1 : ℂ) * triBasis 1) = _
  ring

theorem triangular_of_unit_integral (u : State T) (hN : T.N = 1)
    (hint : ∀ k, ∃ n : ℤ, triBeta * ‖T.lat k‖ ^ 2 = (n : ℝ)) : Triangular u := by
  obtain ⟨r,hr,h⟩ := unit_integral_subperiod hN hint
  obtain ⟨p,w,he⟩ := Sp.of_fn u.u.isLLL (h.quasiPeriodic u.u.quasi_periodic)
  have hw : w ≠ 0 := by
    intro hz
    have hf : u.u.fn = 0 := he.symm.trans (congrArg Sp.fn hz)
    have he' : u.u = 0 := Subtype.ext hf
    have hu := u.unit
    simp [he'] at hu
  obtain ⟨c,hc⟩ := one_flux_simpleZeros (triRot_N r hr) w hw
  exact ⟨r,hr,c,he ▸ hc⟩

end Vortex
