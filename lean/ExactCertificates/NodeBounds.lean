module

public import ExactCertificates.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.GCongr

/-!
# Certified trigonometric products at interpolation nodes

All angles at nodes and midpoints are integer multiples of π/72.
After reflection to [0,π/4], the cubic approximation to sin with a
quintic error bound gives integer enclosures with a common denominator.
-/

@[expose] public section
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real

/-- The periodic factor P from §8. -/
def periodicProduct (t : ℝ) : ℝ :=
  ∏ j ∈ residues, (2 * Real.sin (π / 36 * (t - j))) ^ 2

/-- The coefficient at the double zero in residue class r. -/
def nodeQ (r : ℤ) : ℝ :=
  4 * (π / 36) ^ 2 * ∏ j ∈ residues.erase r, (2 * Real.sin (π / 36 * (r - j))) ^ 2

private def unitScale : ℤ := 300 * 720000 ^ 5

private def low (i : ℤ) : ℤ :=
  300 * (31415 * i) * 720000 ^ 4 - 50 * (31416 * i) ^ 3 * 720000 ^ 2

private def high (i : ℤ) : ℤ :=
  300 * (31416 * i) * 720000 ^ 4 - 50 * (31415 * i) ^ 3 * 720000 ^ 2 +
  3 * (31416 * i) ^ 5

private theorem unitScale_pos : (0 : ℝ) < unitScale := by norm_num [unitScale]

private theorem scaled_sine {i : ℤ} (hi : 0 ≤ i) (hi' : i ≤ 18) :
    0 ≤ (low i : ℝ) ∧
    (low i : ℝ) ≤ unitScale * sin (π / 72 * i) ∧
    (unitScale : ℝ) * sin (π / 72 * i) ≤ high i := by
  let a := (31415 : ℝ) * i / 720000
  let b := (31416 : ℝ) * i / 720000
  let x := π / 72 * i
  have h0 : (0 : ℝ) ≤ i := by exact_mod_cast hi
  have h18 : (i : ℝ) ≤ 18 := by exact_mod_cast hi'
  have ha : 0 ≤ a := by unfold a; positivity
  have hl : a ≤ x := by unfold a x; nlinarith only [mul_le_mul_of_nonneg_right pi_gt_d4.le h0]
  have hu : x ≤ b := by unfold b x; nlinarith only [mul_le_mul_of_nonneg_right pi_lt_d4.le h0]
  have hb : b ≤ 1 := by unfold b; linarith
  have hx := ha.trans hl
  have hL : (low i : ℝ) = unitScale * (a - b ^ 3 / 6) := by
    unfold low unitScale a b
    push_cast
    ring
  have hH : (high i : ℝ) = unitScale * (b - a ^ 3 / 6 + b ^ 5 / 100) := by
    unfold high unitScale a b
    push_cast
    ring
  have hsb := le_of_abs_le (sin_bound (show |x| ≤ 1 by
    rw [abs_of_nonneg hx]; exact hu.trans hb))
  rw [abs_of_nonneg hx] at hsb
  rw [hL, hH]
  have hb₀ := hx.trans hu
  have hb₁ : b ^ 3 ≤ b := pow_le_of_le_one hb₀ hb (by decide)
  have hab : b ≤ 6 * a := by unfold a b; linarith
  refine ⟨mul_nonneg unitScale_pos.le (by linarith),
    mul_le_mul_of_nonneg_left ?_ unitScale_pos.le,
    mul_le_mul_of_nonneg_left ?_ unitScale_pos.le⟩
  · change _ ≤ sin x
    linarith only [hl, pow_le_pow_left₀ hx hu 3, sin_ge_sub_cube hx]
  · change sin x ≤ _
    linarith only [hu, hsb, pow_le_pow_left₀ ha hl 3, pow_le_pow_left₀ hx hu 5]

private def angleFactor (i : ℤ) := (2 * sin (π / 72 * i)) ^ 2
private def scale : ℤ := unitScale ^ 2
private def foldAngle (i : ℤ) := min |i| (72 - |i|)
private def lowerFactor (i : ℤ) :=
  let j := foldAngle i
  if j ≤ 18 then 4 * low j ^ 2 else 4 * (scale - high (36 - j) ^ 2)

private def upperFactor (i : ℤ) :=
  let j := foldAngle i
  if j ≤ 18 then 4 * high j ^ 2 else 4 * (scale - low (36 - j) ^ 2)

private theorem angleFactor_fold (i : ℤ) : angleFactor i = angleFactor (foldAngle i) := by
  have ha : angleFactor i = angleFactor |i| := by
    rcases le_total 0 i with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, angleFactor, angleFactor, Int.cast_neg, mul_neg, sin_neg]
      ring
  rw [ha, foldAngle]
  rcases le_total |i| (72 - |i|) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, angleFactor, angleFactor, Int.cast_sub]
    push_cast
    rw [show π / 72 * (72 - |(i : ℝ)|) = π - π / 72 * |(i : ℝ)| by ring, sin_pi_sub]

private theorem small_factor {j : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 18) :
    4 * (low j : ℝ) ^ 2 ≤ (scale : ℝ) * angleFactor j ∧
    (scale : ℝ) * angleFactor j ≤ 4 * (high j : ℝ) ^ 2 := by
  obtain ⟨hl, hl', hh⟩ := scaled_sine hj hj'
  unfold scale angleFactor
  rw [Int.cast_pow]
  constructor
  · nlinarith only [pow_le_pow_left₀ hl hl' 2]
  · nlinarith only [pow_le_pow_left₀ (hl.trans hl') hh 2]

private theorem factor_enclosure (i : ℤ) (hi : |i| ≤ 72) :
    (lowerFactor i : ℝ) ≤ scale * angleFactor i ∧
    (scale : ℝ) * angleFactor i ≤ upperFactor i := by
  have h₀ : 0 ≤ foldAngle i := le_min (abs_nonneg _) (sub_nonneg.mpr hi)
  have h₁ : foldAngle i ≤ 36 := by unfold foldAngle; omega
  rw [angleFactor_fold]
  unfold lowerFactor upperFactor
  dsimp only
  split_ifs with h
  · push_cast
    exact small_factor h₀ h
  · have he : angleFactor (36 - foldAngle i) = 4 - angleFactor (foldAngle i) := by
      unfold angleFactor
      push_cast
      rw [show π / 72 * (36 - (foldAngle i : ℝ)) = π / 2 - π / 72 * (foldAngle i : ℝ)
        by ring, sin_pi_div_two_sub]
      nlinarith [sin_sq_add_cos_sq (π / 72 * (foldAngle i : ℝ))]
    obtain ⟨hl, hu⟩ := small_factor (j := 36 - foldAngle i) (by omega) (by omega)
    rw [he] at hl hu
    push_cast
    constructor <;> linarith

private theorem lowerFactor_nonneg (i : ℤ) (hi : |i| ≤ 72) : 0 ≤ lowerFactor i := by
  have h : ∀ j : Fin 145, 0 ≤ lowerFactor (j.val - 72 : ℤ) := by decide +kernel
  rw [abs_le] at hi
  let j : Fin 145 := ⟨(i + 72).toNat, by omega⟩
  have he : (j.val : ℤ) - 72 = i := by unfold j; dsimp; omega
  simpa only [he] using h j

private theorem product_enclosure (s : Finset ℤ) (hs : s ⊆ residues) (m : ℤ)
    (hm : 0 ≤ m) (hm' : m ≤ 72) :
    ((∏ j ∈ s, lowerFactor (m-2*j) : ℤ) : ℝ) ≤
        (scale : ℝ) ^ s.card * ∏ j ∈ s, angleFactor (m-2*j) ∧
    (scale : ℝ) ^ s.card * (∏ j ∈ s, angleFactor (m-2*j)) ≤
        ((∏ j ∈ s, upperFactor (m-2*j) : ℤ) : ℝ) := by
  have hj : ∀ j ∈ residues, 0 ≤ j ∧ j < 36 := by decide +kernel
  have hb : ∀ j ∈ s, |m - 2*j| ≤ 72 := by
    intro j h
    obtain ⟨h₀, h₁⟩ := hj j (hs h)
    rw [abs_le]
    omega
  have hn : ∀ j ∈ s, (0 : ℝ) ≤ lowerFactor (m-2*j) := by
    intro j h
    exact_mod_cast lowerFactor_nonneg _ (hb j h)
  push_cast
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  constructor
  · exact Finset.prod_le_prod₀ hn (fun j h => (factor_enclosure _ (hb j h)).1)
  · exact Finset.prod_le_prod₀ (fun j h => (hn j h).trans (factor_enclosure _ (hb j h)).1)
      (fun j h => (factor_enclosure _ (hb j h)).2)

private theorem prefactor_bounds :
    (30459 : ℝ) / 1000000 < 4*(π/36)^2 ∧ 4*(π/36)^2 < (30462 : ℝ)/1000000 := by
  constructor <;> nlinarith [pi_lt_d4, pi_gt_d4]

set_option maxHeartbeats 4000000 in
private theorem node_table :
    ∀ r ∈ residues, 1000000 * scale ^ (residues.erase r).card <
      7 * 30459 * ∏ j ∈ residues.erase r, lowerFactor (2*r-2*j) := by
  decide +kernel

private theorem first_node_table :
    3 * 30462 * (∏ j ∈ residues.erase 1, upperFactor (2-2*j)) <
      1000000 * scale ^ (residues.erase 1).card := by
  decide +kernel

private theorem scale_pos : (0 : ℝ) < scale := by
  rw [scale, Int.cast_pow]
  exact pow_pos unitScale_pos _

private theorem nodeQ_expansion (r : ℤ) :
    nodeQ r = 4 * (π/36)^2 * ∏ j ∈ residues.erase r, angleFactor (2*r-2*j) := by
  unfold nodeQ
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold angleFactor
  push_cast
  congr 3
  ring

private theorem factor_prod_nonneg (s : Finset ℤ) (m : ℤ) :
    0 ≤ ∏ j ∈ s, angleFactor (m-2*j) := Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem nodeQ_lower {r : ℤ} (hr : r ∈ residues) : 1 / 7 < nodeQ r := by
  have hr' : ∀ j ∈ residues, 0 ≤ j ∧ j < 36 := by decide +kernel
  obtain ⟨h₀,h₁⟩ := hr' _ hr
  have hp := (product_enclosure _ (Finset.erase_subset r residues)
    (2*r) (by omega) (by omega)).1
  have ht := Int.cast_lt (R := ℝ) |>.mpr (node_table r hr)
  push_cast at hp ht
  rw [nodeQ_expansion]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right prefactor_bounds.1.le
    (factor_prod_nonneg _ _))
  apply lt_of_mul_lt_mul_left _ (pow_nonneg scale_pos.le (residues.erase r).card)
  linarith only [hp, ht]

/-- A tighter reciprocal bound used in the finite-to-tail coupling estimate. -/
def reciprocalQBound (r : ℤ) : ℤ :=
  if r = 1 then 4 else if r = 3 then 7 else if r = 4 then 5 else 1

set_option maxHeartbeats 4000000 in
private theorem reciprocal_table :
    ∀ r ∈ residues, 0 < reciprocalQBound r ∧
      1000000 * scale ^ (residues.erase r).card <
        reciprocalQBound r * 30459 * ∏ j ∈ residues.erase r, lowerFactor (2*r-2*j) := by
  decide +kernel

theorem reciprocalQ_bound {r : ℤ} (hr : r ∈ residues) :
    1 / nodeQ r ≤ reciprocalQBound r := by
  have hr' : ∀ j ∈ residues, 0 ≤ j ∧ j < 36 := by decide +kernel
  obtain ⟨h₀,h₁⟩ := hr' _ hr
  have hp := (product_enclosure _ (Finset.erase_subset r residues)
    (2*r) (by omega) (by omega)).1
  obtain ⟨hm,hu⟩ := reciprocal_table r hr
  have hm' : 0 < (reciprocalQBound r : ℝ) := by exact_mod_cast hm
  have ht := Int.cast_lt (R := ℝ) |>.mpr hu
  push_cast at hp ht
  rw [div_le_iff₀ ((by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hr)), nodeQ_expansion]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right prefactor_bounds.1.le (factor_prod_nonneg _ _)) hm'.le)
  apply le_of_mul_le_mul_left _ (pow_pos scale_pos (residues.erase r).card)
  linarith only [mul_le_mul_of_nonneg_left hp hm'.le, ht]

theorem nodeQ_first : nodeQ 1 < 1 / 3 := by
  have hp := (product_enclosure _ (Finset.erase_subset 1 residues)
    2 (by decide) (by decide)).2
  have ht := Int.cast_lt (R := ℝ) |>.mpr first_node_table
  push_cast at hp ht
  rw [nodeQ_expansion, mul_one]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right prefactor_bounds.2.le
    (factor_prod_nonneg _ _)) ?_
  apply lt_of_mul_lt_mul_left _ (pow_nonneg scale_pos.le (residues.erase 1).card)
  linarith only [hp, ht]

theorem nodeQ_first_pos : 0 < nodeQ 1 :=
  lt_trans (by norm_num) (nodeQ_lower (r := 1) (by decide))

/-- All consecutive pairs within a period, including the last gap to 36. -/
def consecutivePairs : Finset (ℤ × ℤ) :=
  {(0,1), (1,3), (3,4), (4,7), (7,9), (9,12), (12,13), (13,16), (16,19),
   (19,21), (21,25), (25,27), (27,28), (28,31), (31,36)}

set_option maxHeartbeats 4000000 in
private theorem midpoint_table :
    ∀ p ∈ consecutivePairs, 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ 72 ∧
      scale ^ residues.card * (p.2-p.1)^2 <
        80 * ∏ j ∈ residues, lowerFactor (p.1+p.2-2*j) := by
  decide +kernel

theorem midpoint_product {a b : ℤ} (h : (a,b) ∈ consecutivePairs) :
    1 / 20 * (((b:ℝ)-a)/2)^2 < periodicProduct (((a:ℝ)+b)/2) := by
  obtain ⟨hl, hu, he⟩ := midpoint_table _ h
  have hp := (product_enclosure residues (Finset.Subset.refl _) (a+b) hl hu).1
  have ht := Int.cast_lt (R := ℝ) |>.mpr he
  dsimp only at ht
  push_cast at hp ht
  have heq : periodicProduct (((a:ℝ)+b)/2) =
      ∏ j ∈ residues, angleFactor (a+b-2*j) := by
    apply Finset.prod_congr rfl
    intro j _
    unfold angleFactor
    push_cast
    congr 3
    ring
  rw [heq]
  apply lt_of_mul_lt_mul_left _ (pow_nonneg scale_pos.le residues.card)
  linarith only [hp, ht]

/-- Scaled cotangent contribution to the logarithmic derivative of a single
remaining sine factor. -/
def nodeCot (i : ℤ) := π / 18 * cos (π / 36 * i) / sin (π / 36 * i)

/-- Lower endpoints in thousandths, for i = 1, ..., 18. -/
private def cotFloor (i : ℤ) : ℤ :=
  [0, 1994, 989, 651, 479, 374, 302, 249, 207, 174, 145, 121, 100, 81, 63, 46, 30, 15, 0][i.toNat]?.getD 0

private def cotTest (i : ℤ) :=
  0 ≤ cotFloor i ∧ 0 < lowerFactor (2*i) ∧ upperFactor (2*i) ≤ 4*scale ∧
    (180*cotFloor i)^2 * upperFactor (2*i) ≤ 31415^2 * (4*scale - upperFactor (2*i)) ∧
    31416^2 * (4*scale - lowerFactor (2*i)) ≤ (180*(cotFloor i+2))^2 * lowerFactor (2*i)

private theorem cotTest_correct (i : ℤ) (hi : 1 ≤ i) (hi' : i ≤ 18) :
    cotTest i := by
  have htab : ∀ k : Fin 19, 1 ≤ (k.val : ℤ) →
      0 ≤ cotFloor k.val ∧ 0 < lowerFactor (2*k.val) ∧ upperFactor (2*k.val) ≤ 4*scale ∧
      (180*cotFloor k.val)^2 * upperFactor (2*k.val) ≤
        31415^2 * (4*scale - upperFactor (2*k.val)) ∧
      31416^2 * (4*scale - lowerFactor (2*k.val)) ≤
        (180*(cotFloor k.val+2))^2 * lowerFactor (2*k.val) := by decide +kernel
  let k : Fin 19 := ⟨i.toNat, by omega⟩
  have he : (k.val : ℤ) = i := by unfold k; dsimp; omega
  unfold cotTest
  rw [← he]
  exact htab k (by omega)

private theorem cotTest_real {i : ℤ} (hi : 1 ≤ i) (hi' : i ≤ 18) :
    0 ≤ (cotFloor i : ℝ) ∧
    (180*(cotFloor i : ℝ))^2 * angleFactor (2*i) ≤
      (10000 * π)^2 * (4 - angleFactor (2*i)) ∧
    (10000 * π)^2 * (4 - angleFactor (2*i)) ≤
      (180*((cotFloor i : ℝ)+2))^2 * angleFactor (2*i) := by
  obtain ⟨h₀, h₁, h₂, hL, hU⟩ := cotTest_correct i hi hi'
  have h := factor_enclosure (2*i) (by rw [abs_le]; omega)
  have hl := Int.cast_le (R := ℝ) |>.mpr hL
  have hu := Int.cast_le (R := ℝ) |>.mpr hU
  have he := Int.cast_le (R := ℝ) |>.mpr h₂
  push_cast at hl hu he
  have hp : (0:ℝ) < 10000*π := by positivity
  have hp₁ : (31415:ℝ)^2 ≤ (10000*π)^2 := by nlinarith [pi_gt_d4]
  have hp₂ : (10000*π)^2 ≤ (31416:ℝ)^2 := by nlinarith [pi_lt_d4]
  have hn : 0 ≤ 4*(scale:ℝ) - scale*angleFactor (2*i) := sub_nonneg.mpr (h.2.trans he)
  refine ⟨by exact_mod_cast h₀, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ scale_pos
    linarith only [mul_le_mul_of_nonneg_left h.2 (sq_nonneg (180*(cotFloor i:ℝ))), hl, h.2,
      mul_le_mul_of_nonneg_right hp₁ hn]
  · apply le_of_mul_le_mul_left _ scale_pos
    linarith only [mul_le_mul_of_nonneg_left h.1 (sq_nonneg (180*((cotFloor i:ℝ)+2))), hu, h.1,
      mul_le_mul_of_nonneg_right hp₂ hn]

private theorem nodeCot_small {i : ℤ} (hi : 1 ≤ i) (hi' : i ≤ 18) :
    (cotFloor i : ℝ) ≤ 1000 * nodeCot i ∧ 1000 * nodeCot i ≤ (cotFloor i : ℝ)+2 := by
  obtain ⟨h₀, hl, hu⟩ := cotTest_real hi hi'
  let x := π / 36 * i
  have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : (i:ℝ) ≤ 18 := by exact_mod_cast hi'
  have hx : 0 < x := by unfold x; nlinarith [pi_pos]
  have hx' : x ≤ π/2 := by unfold x; nlinarith [pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have hc := cos_nonneg_of_mem_Icc (show x ∈ Set.Icc (-(π/2)) (π/2)
    from ⟨by linarith [pi_pos], hx'⟩)
  have he : angleFactor (2*i) = (2*sin x)^2 := by
    unfold angleFactor x
    push_cast
    congr 3
    ring
  rw [he, show 4-(2*sin x)^2 = 4*cos x^2 by nlinarith [sin_sq_add_cos_sq x]] at hl hu
  change (cotFloor i : ℝ) ≤ 1000 * (π/18*cos x / sin x) ∧
    1000 * (π/18*cos x / sin x) ≤ (cotFloor i : ℝ)+2
  rw [← mul_div_assoc, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [hl]
  · apply le_of_sq_le_sq _ (by positivity)
    linarith only [hu]

private def cotStart (i : ℤ) :=
  let j := if i < 0 then i+36 else i
  if j ≤ 18 then cotFloor j else -(cotFloor (36-j)+2)

private theorem nodeCot_bound (i : ℤ) (hi : -36 < i) (hi' : i < 36) (hne : i ≠ 0) :
    (cotStart i : ℝ) ≤ 1000 * nodeCot i ∧ 1000 * nodeCot i ≤ (cotStart i : ℝ)+2 := by
  let j := if i < 0 then i+36 else i
  have hj₀ : 1 ≤ j := by unfold j; split <;> omega
  have hj₁ : j < 36 := by unfold j; split <;> omega
  have he : nodeCot i = nodeCot j := by
    unfold j
    split
    · unfold nodeCot
      push_cast
      rw [show π/36 * ((i:ℝ)+36) = π/36*i + π by ring, cos_add_pi, sin_add_pi]
      ring
    · rfl
  rw [he]
  change ((if j ≤ 18 then cotFloor j else -(cotFloor (36-j)+2) : ℤ) : ℝ) ≤ _ ∧
    _ ≤ ((if j ≤ 18 then cotFloor j else -(cotFloor (36-j)+2) : ℤ) : ℝ)+2
  split_ifs with h
  · exact nodeCot_small hj₀ h
  have h' : nodeCot (36 - j) = -nodeCot j := by
    unfold nodeCot
    push_cast
    rw [show π/36 * (36-(j:ℝ)) = π-π/36*j by ring, cos_pi_sub, sin_pi_sub]
    ring
  obtain ⟨hl, hu⟩ := nodeCot_small (i := 36-j) (by omega) (by omega)
  rw [h'] at hl hu
  push_cast
  constructor <;> linarith

private theorem cot_sum_table :
    ∀ r ∈ residues, -3000 < ∑ j ∈ residues.erase r, cotStart (r-j) ∧
      (∑ j ∈ residues.erase r, (cotStart (r-j)+2)) < 3000 := by
  decide +kernel

theorem nodeCot_sum {r : ℤ} (hr : r ∈ residues) :
    |∑ j ∈ residues.erase r, nodeCot (r-j)| < 3 := by
  have htab : ∀ j ∈ residues, 0 ≤ j ∧ j < 36 := by decide +kernel
  have h : ∀ j ∈ residues.erase r, (cotStart (r-j) : ℝ) ≤ 1000 * nodeCot (r-j) ∧
      1000 * nodeCot (r-j) ≤ (cotStart (r-j) : ℝ)+2 := by
    intro j hj
    obtain ⟨h₀, h₁⟩ := htab r hr
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨h₂, h₃⟩ := htab j hj
    exact nodeCot_bound (r-j) (by omega) (by omega) (by omega)
  have hl := Int.cast_lt (R := ℝ) |>.mpr (cot_sum_table _ hr).1
  have hu := Int.cast_lt (R := ℝ) |>.mpr (cot_sum_table _ hr).2
  push_cast at hl hu
  rw [abs_lt]
  constructor
  · have he := hl.trans_le (Finset.sum_le_sum fun j hj => (h j hj).1)
    rw [← Finset.mul_sum] at he
    linarith only [he]
  · have he := (Finset.sum_le_sum fun j hj => (h j hj).2).trans_lt hu
    rw [← Finset.mul_sum] at he
    linarith only [he]

end
end TriangularVortexLattices.ExactCertificates
