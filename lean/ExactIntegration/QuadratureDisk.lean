import ExactCertificates.Band

/-!
# Holomorphic estimates on the thirty frequency panels

Each panel of length 1/36 has a concentric disk of radius 1/36.
The normalized Fourier exponent has strictly negative real part there.
-/

noncomputable section
namespace TriangularVortexLattices.ExactCertificates.Quadrature
open MeasureTheory Metric Spectrum
open scoped Real

def width (y : ℂ) := (beta:ℂ) * (h - y * Complex.I)

theorem width_real (y : ℝ) : width y = bandWidth y := rfl

theorem width_re (y : ℂ) : (width y).re = beta * (h + y.im) := by
  simp [width, Complex.mul_re, Complex.mul_im]

theorem width_normSq (y : ℂ) :
    Complex.normSq (width y) = 3/4 * ((h + y.im)^2 + y.re^2) := by
  rw [← beta_sq, Complex.normSq_apply, width_re]
  simp [width, Complex.mul_im]
  ring

variable {c : ℝ} {y : ℂ}

theorem disk_im (hy : y ∈ closedBall (c:ℂ) (1/36)) : |y.im| ≤ 1/36 := by
  rw [mem_closedBall, dist_eq_norm] at hy
  simpa using (Complex.abs_im_le_norm _).trans hy

theorem disk_norm (hc : |c| ≤ 15/18) (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    ‖y‖ ≤ 15/18 + 1/36 := by
  rw [mem_closedBall, dist_eq_norm] at hy
  simpa [add_comm] using (norm_le_norm_sub_add y c).trans (add_le_add hy
    (show ‖(c:ℂ)‖ ≤ 15/18 by simpa using hc))

theorem width_lower (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    beta * (h - 1/36) ≤ ‖width y‖ := by
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [width_re]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (disk_im hy)).1]) beta_pos.le

theorem width_nonzero (hy : y ∈ closedBall (c:ℂ) (1/36)) : width y ≠ 0 :=
  norm_pos_iff.mp ((mul_pos beta_pos (by norm_num [h] : 0 < h - 1/36)).trans_le (width_lower hy))

theorem amplitude_bound (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    ‖(width y)⁻¹‖ ≤ 4 := by
  rw [norm_inv, ← one_div, div_le_iff₀ (norm_pos_iff.mpr (width_nonzero hy))]
  have hl := width_lower hy
  unfold h at hl
  linarith [beta_bounds.1]

theorem direct_rate_disk (y : ℂ) : rate (width y) = (π:ℂ) * y * Complex.I := by
  have hb : (beta:ℂ) ≠ 0 := by exact_mod_cast beta_pos.ne'
  rw [rate, width]
  field_simp
  ring

theorem direct_norm (hc : |c| ≤ 15/18) (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    ‖rate (width y)‖ ≤ 3 := by
  rw [direct_rate_disk, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  exact (mul_le_mul Real.pi_lt_d4.le (disk_norm hc hy) (norm_nonneg _) (by norm_num)).trans
    (by norm_num)

theorem transformed_norm (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    ‖rate (width y)⁻¹‖ ≤ 16 := by
  apply (rate_norm _).trans
  have hm := div_le_div₀ (by norm_num : (0:ℝ) ≤ 4) (amplitude_bound hy)
    (by norm_num : (0:ℝ) < 433/500) beta_bounds.1
  exact (mul_le_mul Real.pi_lt_d4.le (add_le_add le_rfl hm)
    (by have := beta_pos; unfold h; positivity) (by norm_num)).trans (by norm_num [h])

theorem direct_re (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    (rate (width y)).re ≤ π / 36 := by
  rw [rate_re, width_re, mul_div_cancel_left₀ _ beta_pos.ne']
  exact (mul_le_mul_of_nonneg_left
    (show h - (h + y.im) ≤ 1/36 by linarith [(abs_le.mp (disk_im hy)).1]) Real.pi_pos.le).trans
    (by linarith)

theorem transformed_re (hc : |c| ≤ 15/18) (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    (rate (width y)⁻¹).re < 0 := by
  have h₁ : h - 1/36 ≤ h + y.im := by linarith [(abs_le.mp (disk_im hy)).1]
  have h₂ : h + y.im ≤ h + 1/36 := by linarith [(abs_le.mp (disk_im hy)).2]
  have h₃ : y.re^2 ≤ (15/18 + 1/36)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans (disk_norm hc hy)) 2
  have h₄ : 0 < h + y.im := (by norm_num [h] : 0 < h - 1/36).trans_le h₁
  have h₅ := pow_le_pow_left₀ h₄.le h₂ 2
  rw [rate_re, Complex.inv_re, width_re, width_normSq, div_right_comm, mul_div_cancel_left₀ _ beta_pos.ne']
  apply mul_neg_of_pos_of_neg Real.pi_pos
  rw [sub_neg, lt_div_iff₀ (by positivity)]
  unfold h at *
  linarith

end TriangularVortexLattices.ExactCertificates.Quadrature

