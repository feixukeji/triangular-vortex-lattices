import ExactCertificates.SpectralDeriv

/-!
# The band of nonperiodic interpolation columns

The direct spectrum is supported in |y| ≤ 15/18. The Fourier transform of
each frequency after normalization has amplitude at most 3.4, exponential
rate of modulus at most 14, and real part at most -0.69. All comparisons
are performed over the reals and use exact rational bounds.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open SQ MeasureTheory Set Filter Topology
open scoped Real FourierTransform ComplexConjugate
open Spectrum

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def bandWidth (y : ℝ) := (beta:ℂ) * (h - (y:ℂ) * Complex.I)

theorem bandWidth_re (y : ℝ) : (bandWidth y).re = beta*h := by
  simp [bandWidth, Complex.mul_re]

theorem bandWidth_normSq (y : ℝ) :
    Complex.normSq (bandWidth y) = 3/4 * (h^2+y^2) := by
  rw [← beta_sq, Complex.normSq_apply]
  simp [bandWidth, Complex.mul_re, Complex.mul_im]
  ring

theorem bandWidth_bound {y : ℝ} (hy : |y| ≤ 15/18) : ‖bandWidth y‖ ≤ 1 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  apply le_of_sq_le_sq _ zero_le_one
  rw [← Complex.normSq_eq_norm_sq, bandWidth_normSq, h]
  linarith only [hs]

theorem normalization_amplitude : (beta*h)⁻¹ ≤ 34/10 := by
  have hb := beta_pos
  rw [h, ← one_div, div_le_iff₀ (by positivity)]
  linarith [beta_bounds.1]

theorem direct_rate (y : ℝ) : rate (bandWidth y) = (π:ℂ) * y * Complex.I := by
  have hb : (beta:ℂ) ≠ 0 := by exact_mod_cast beta_pos.ne'
  rw [rate, bandWidth]
  field_simp
  ring

theorem transform_rate : π * (h + (beta*h)⁻¹ / beta) ≤ 14 := by
  have hb := beta_pos
  have hm := div_le_div₀ (by norm_num : (0:ℝ) ≤ 34/10) normalization_amplitude
    (by norm_num : (0:ℝ) < 433/500) beta_bounds.1
  have hl : 0 ≤ h + (beta*h)⁻¹ / beta := by unfold h; positivity
  have hu := mul_le_mul Real.pi_lt_d4.le (add_le_add le_rfl hm) hl
    (by norm_num : (0:ℝ) ≤ 3.1416)
  unfold h at hu ⊢
  exact hu.trans (by norm_num)

theorem transform_decay {y : ℝ} (hy : |y| ≤ 15/18) :
    (rate (bandWidth y)⁻¹).re ≤ -(69/100) := by
  have hh : 0 < h := by norm_num [h]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  have he : (bandWidth y)⁻¹.re / beta = h / (3/4 * (h^2+y^2)) := by
    rw [Complex.inv_re, bandWidth_re, bandWidth_normSq]
    have hb := beta_pos
    field_simp
  have hl : h / (3/4 * (h^2 + (15/18)^2)) ≤ h / (3/4 * (h^2 + y^2)) :=
    div_le_div_of_nonneg_left hh.le (by positivity) (by linarith only [hs])
  rw [rate_re, he]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hl h) Real.pi_pos.le).trans ?_
  unfold h
  linarith only [Real.pi_gt_d6]

structure Band (μ : Measure α) where
  weight : α → ℂ
  freq : α → ℝ
  integrable : Integrable weight μ
  measurable : Measurable freq
  bound : ∀ y, |freq y| ≤ 15/18

namespace Band

variable (B : Band μ)

def spectrum : Spectrum μ where
  weight := B.weight
  width y := bandWidth (B.freq y)
  integrable := B.integrable
  measurable := by have hm := B.measurable
                   unfold bandWidth
                   fun_prop
  lower := beta*h
  upper := 1
  lower_pos := mul_pos beta_pos (by norm_num [h])
  upper_pos := one_pos
  re_lower y := (bandWidth_re _).ge
  norm_upper y := bandWidth_bound (B.bound y)

theorem dual_absMoment (n : ℕ) :
    B.spectrum.dual.normalized.absMoment n ≤ 14^n * (34/10 * B.spectrum.mass) := by
  apply (B.spectrum.dual.normalized.absMoment_bound n).trans
  rw [normalized_mass]
  exact mul_le_mul (pow_le_pow_left₀ B.spectrum.dual.normalized.nonneg transform_rate n)
    (B.spectrum.dual_mass.trans
      (mul_le_mul_of_nonneg_right normalization_amplitude B.spectrum.mass_nonneg))
    B.spectrum.dual.mass_nonneg (by positivity)

theorem dual_derivative (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv n B.spectrum.dual.normalized.profile t| ≤
      14^n * (34/10 * B.spectrum.mass) * Real.exp (-(69/100)*t) :=
  (B.spectrum.dual.normalized.derivative_bound n
    (fun y => transform_decay (B.bound y)) ht).trans
      (mul_le_mul_of_nonneg_right (B.dual_absMoment n) (Real.exp_pos _).le)

theorem direct_derivative (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv n B.spectrum.normalized.profile t| ≤ B.spectrum.normalized.absMoment n := by
  have h₁ : ∀ y, (B.spectrum.normalized.exponent y).re ≤ -0 := by
    intro y
    change (rate (bandWidth (B.freq y))).re ≤ _
    simp [direct_rate, Complex.mul_re, Complex.mul_im]
  simpa using B.spectrum.normalized.derivative_bound n h₁ ht

/-- Exact contribution of both sides of a nonperiodic unit column. -/
theorem curvature_bound (hm : B.spectrum.mass ≤ 120)
    (h₂ : B.spectrum.normalized.absMoment 2 ≤ 320) {t : ℝ} (ht : 0 ≤ t) :
    (|iteratedDeriv 2 B.spectrum.normalized.profile t| +
      |iteratedDeriv 2 B.spectrum.dual.normalized.profile t|) / 2 ≤ 40144 := by
  have h₀ := (B.direct_derivative 2 ht).trans h₂
  have h₁ := (B.dual_derivative 2 ht).trans (mul_le_of_le_one_right
    (by have := B.spectrum.mass_nonneg
        positivity) (Real.exp_le_one_iff.mpr (by linarith)))
  linarith only [hm,h₀,h₁]

end Band

end
end TriangularVortexLattices.ExactCertificates
