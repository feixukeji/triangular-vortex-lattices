import Mathlib

/-!
# Packing separated points in the complex plane

We compare areas of disjoint disks, then apply the resulting bound on each
side of the line joining the centres of two thin annuli.
-/

open scoped Real

namespace Vortex

open MeasureTheory Metric in
/-- Disjoint open disks of radius `s / 2` fit in a disk of radius `s / 2 + R`. -/
theorem disk_card {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) (E : Finset ℂ)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → s ≤ ‖x-y‖)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, ‖x-y‖ ≤ R) :
    (E.card : ℝ) ≤ 100 * (1+R/s)^2 := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [Finset.card_empty, Nat.cast_zero]
    positivity
  have hd : (E : Set ℂ).PairwiseDisjoint (fun x => ball x (s / 2)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [add_halves, dist_eq_norm]
    exact hsep x hx y hy hxy
  have hsub : (⋃ x ∈ E, ball x (s / 2)) ⊆ ball a (s / 2 + R) := by
    refine Set.iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_eq_norm]
    exact add_le_add le_rfl (hdiam x hx a ha)
  have area (x : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball x r) = r ^ 2 * π := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi]
  have hv : (E.card : ℝ) * ((s / 2) ^ 2 * π) ≤ (s / 2 + R) ^ 2 * π := by
    calc
      _ = volume.real (⋃ x ∈ E, ball x (s / 2)) := by
        rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)]
        simp only [area _ (half_pos hs).le, Finset.sum_const, nsmul_eq_mul]
      _ ≤ volume.real (ball a (s / 2 + R)) := measureReal_mono hsub
      _ = _ := area a (by positivity)
  rw [← mul_assoc] at hv
  calc
    (E.card : ℝ) ≤ ((s / 2 + R) / (s / 2)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact le_of_mul_le_mul_right hv Real.pi_pos
    _ ≤ (10 * (1 + R / s)) ^ 2 := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
      field_simp
      linarith
    _ = _ := by ring

/-- In coordinates with centres `0` and `l`, subtraction of the two squared
distances controls the horizontal displacement from the perpendicular bisector.
Their average then controls the squared height. -/
private lemma annulus_coords {s w l : ℝ} (hs : 0 < s) (hw : 0 ≤ w) (hl : s ≤ l)
    {x : ℂ} (hx : |‖x‖^2-1| ≤ w ∧ |‖x - (l : ℂ)‖^2-1| ≤ w) :
    |x.re - l / 2| ≤ w / s ∧ |x.im ^ 2 - (1 - (l / 2) ^ 2)| ≤ w + (w / s) ^ 2 := by
  have hl' := hs.trans_le hl
  simp only [abs_le, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hx
  have hre : |x.re - l / 2| ≤ w / s := by
    refine le_trans ?_ (div_le_div_of_nonneg_left hw hs hl)
    rw [abs_le, ← neg_div, div_le_iff₀ hl', le_div_iff₀ hl']
    constructor <;> linarith only [hx]
  have hsq := sq_le_sq' (abs_le.mp hre).1 (abs_le.mp hre).2
  refine ⟨hre, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hx, hsq]
  · linarith only [hx, sq_nonneg (x.re - l / 2), sq_nonneg (w / s)]

private lemma annulus_half_diam {s w l : ℝ} (hs : 0 < s) (hw : 0 ≤ w) (hl : s ≤ l)
    {x y : ℂ} (hx : |‖x‖^2-1| ≤ w ∧ |‖x - (l : ℂ)‖^2-1| ≤ w)
    (hy : |‖y‖^2-1| ≤ w ∧ |‖y - (l : ℂ)‖^2-1| ≤ w) (hsign : 0 ≤ x.im * y.im) :
    ‖x - y‖ ≤ 5 * (s + w / s) := by
  obtain ⟨hxr, hxi⟩ := annulus_coords hs hw hl hx
  obtain ⟨hyr, hyi⟩ := annulus_coords hs hw hl hy
  have gap {a b c r : ℝ} (ha : |a - c| ≤ r) (hb : |b - c| ≤ r) : |a - b| ≤ 2 * r := by
    rw [two_mul]
    exact (abs_sub_le a c b).trans (add_le_add ha (by rwa [abs_sub_comm c b]))
  have hr := abs_le.mp (gap hxr hyr)
  have hre := sq_le_sq' hr.1 hr.2
  -- For heights of the same sign, |a - b| ≤ |a + b|.
  have him : (x.im - y.im) ^ 2 ≤ |x.im ^ 2 - y.im ^ 2| := by
    rw [sq_sub_sq, abs_mul, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mp (by linarith only [hsign])) (abs_nonneg _)
  have hnorm := Complex.sq_norm_sub_sq_re (x - y)
  rw [Complex.sub_re, Complex.sub_im] at hnorm
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hnorm, hre, him.trans (gap hxi hyi), mul_div_cancel₀ w hs.ne',
    hw, sq_nonneg s, sq_nonneg (w / s)]

/-- A separated set in the intersection of two annuli with separated centres. -/
theorem annulus_card {s w : ℝ} (hs : 0 < s) (hw : 0 ≤ w) {z : ℂ} (hz : s ≤ ‖z‖)
    (E : Finset ℂ) (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → s ≤ ‖x-y‖)
    (hr : ∀ x ∈ E, |‖x‖^2-1| ≤ w ∧ |‖x-z‖^2-1| ≤ w) :
    (E.card : ℝ) ≤ 100000 * (1+w/s^2)^2 := by
  classical
  -- Rotate the line of centres to the real axis.
  let u := (‖z‖ : ℂ) / z
  have hz' := hs.trans_le hz
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_of_nonneg hz'.le, div_self hz'.ne']
  have huz : u * z = (‖z‖ : ℂ) := div_mul_cancel₀ _ (norm_pos_iff.mp hz')
  have hrot (x : ℂ) (hx : x ∈ E) :
      |‖u * x‖^2-1| ≤ w ∧ |‖u * x - (‖z‖ : ℂ)‖^2-1| ≤ w := by
    rw [← huz, ← mul_sub, norm_mul, norm_mul, hu, one_mul, one_mul]
    exact hr x hx
  have half (p : ℂ → Prop) [DecidablePred p]
      (hp : ∀ x, p x → ∀ y, p y → 0 ≤ (u * x).im * (u * y).im) :
      ((E.filter p).card : ℝ) ≤ 100 * (1 + 5 * (s + w / s) / s) ^ 2 := by
    refine disk_card hs (by positivity) _ ?_ ?_
    · intro x hx y hy
      exact hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    · intro x hx y hy
      obtain ⟨hxE, hpx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyE, hpy⟩ := Finset.mem_filter.mp hy
      have hd := annulus_half_diam hs hw hz (hrot x hxE) (hrot y hyE) (hp x hpx y hpy)
      rwa [← mul_sub, norm_mul, hu, one_mul] at hd
  let p (x : ℂ) := 0 ≤ (u * x).im
  have hpos := half p (fun _ hx _ hy => mul_nonneg hx hy)
  have hneg := half (fun x => ¬ p x) (fun _ hx _ hy =>
    mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx) (le_of_not_ge hy))
  rw [← Finset.card_filter_add_card_filter_not p, Nat.cast_add]
  refine (add_le_add hpos hneg).trans ?_
  have hscale : 5 * (s + w / s) / s = 5 * (1 + w / s ^ 2) := by
    field_simp
  rw [hscale]
  linarith only [show 0 ≤ w / s ^ 2 by positivity, sq_nonneg (w / s ^ 2)]

end Vortex
