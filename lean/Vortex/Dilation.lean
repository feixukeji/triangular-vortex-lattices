import SQ.Radial
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dilation of a radial Fourier pair in two real dimensions
-/
open SQ MeasureTheory
open scoped FourierTransform Real InnerProductSpace
noncomputable section
namespace Vortex

private lemma dilate_decay {f : ℝ → ℝ}
    (hf : ∃ C, ∀ x, 0 ≤ x → |f x| ≤ C / (1+x)^2)
    {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∃ C, ∀ x, 0 ≤ x → |c*f (a*x)| ≤ C / (1+x)^2 := by
  obtain ⟨C,h⟩ := hf
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0 le_rfl)
  let b := min 1 a
  have hb : 0 < b := lt_min one_pos ha
  refine ⟨|c| * C / b^2, fun x hx => ?_⟩
  rw [abs_mul, div_div, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left (h (a*x) (by positivity)) (abs_nonneg _)).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [mul_add,mul_one]
  exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) hx)

theorem dilate_fourier (P : RadialPair) {d : ℝ} (hd : 0 < d) (ξ : Plane) :
    𝓕 (fun x : Plane => (P.f (‖x‖^2 / d) : ℂ)) ξ =
      ((d * P.g (d * ‖ξ‖^2) : ℝ) : ℂ) := by
  let r := Real.sqrt d
  have hr : 0 < r := Real.sqrt_pos.mpr hd
  have he : r ^ 2 = d := Real.sq_sqrt hd.le
  have hnorm (x : Plane) : ‖r⁻¹ • x‖ ^ 2 = ‖x‖^2 / d := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,mul_pow,inv_pow,he,div_eq_inv_mul]
  have hinner (x : Plane) : ⟪r⁻¹ • x, r • ξ⟫_ℝ = ⟪x,ξ⟫_ℝ := by
    rw [real_inner_smul_left,real_inner_smul_right,inv_mul_cancel_left₀ hr.ne']
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane)
    (fun x : Plane => Complex.exp (((-2 * π * ⟪x,r • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      (P.f (‖x‖^2) : ℂ)) hr.le
  have hξ : ‖r • ξ‖^2 = d * ‖ξ‖^2 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, he]
  simp only [hinner,hnorm,finrank_euclideanSpace_fin,he] at h
  have hp := P.fourier (r • ξ)
  rw [Real.fourier_eq', hξ] at hp
  rw [Real.fourier_eq', h, hp, Complex.real_smul, Complex.ofReal_mul]

def dilate (P : RadialPair) {d : ℝ} (hd : 0 < d) : RadialPair where
  f x := P.f (x/d)
  g x := d * P.g (d*x)
  cont_f := P.cont_f.comp (by fun_prop)
  cont_g := continuous_const.mul (P.cont_g.comp (by fun_prop))
  decay_f := by simpa only [one_mul, ← div_eq_inv_mul] using dilate_decay P.decay_f (inv_pos.mpr hd) 1
  decay_g := dilate_decay P.decay_g hd d
  fourier := dilate_fourier P hd

end Vortex
