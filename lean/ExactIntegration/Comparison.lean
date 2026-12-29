module

public import ExactIntegration.Moments

/-!
# Integrating the rational certificate identity

The analytic hypotheses here concern only scalar radii and thickness. The
resulting identity holds for each radius before performing the lattice sum.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates

namespace Vortex

theorem integrableOn_U {a K t : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (ht : 0 ≤ t) :
    IntegrableOn (fun z ↦ U (s z) t * lambdaDensity a K z) (Ioi 0) := by
  apply Integrable.mono' ((integrableOn_lambdaDensity ha hK).const_mul (max 1 t))
  · unfold U D s lambdaDensity
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  obtain ⟨hu, hu'⟩ := U_bounds (s_pos hz) (s_lt_one hz).le ht
  have hd := (lambdaDensity_pos a hK hz).le
  rw [Real.norm_of_nonneg (mul_nonneg hu hd)]
  exact mul_le_mul_of_nonneg_right hu' hd

theorem integrableOn_scaled_W {a K t : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (ht : 0 ≤ t) :
    IntegrableOn (fun z ↦ s z * (1 - s z) * W (s z) t * lambdaDensity a K z) (Ioi 0) := by
  apply Integrable.mono' ((integrableOn_lambdaDensity ha hK).const_mul (1 + t ^ 2))
  · unfold W D p s lambdaDensity
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hd := (lambdaDensity_pos a hK hz).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_right (scaled_W_bounds (s_pos hz) (s_lt_one hz).le ht) hd

theorem integral_scaled_W_coeff {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    (∫ z in Ioi (0 : ℝ), s z * (1 - s z) * lambdaDensity a K z) =
      moment a K 1 - moment a K 2 := by
  rw [moment, moment, ← integral_sub (integrableOn_moment ha hK 1) (integrableOn_moment ha hK 2)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  dsimp only
  ring

theorem integral_C_sub_U {a K t : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (ht : 0 ≤ t) :
    (∫ z in Ioi (0 : ℝ), C v (s z) * lambdaDensity a K z) - F a (R K * √t) =
      (v - t) * moment a K 1 +
      ∫ z in Ioi (0 : ℝ), s z * (1 - s z) * W (s z) t * lambdaDensity a K z := by
  have hi := (integrableOn_moment ha hK 1).const_mul (v - t)
  rw [F_eq_U_integral ha hK ht,
    ← integral_sub (integral_C_moments ha hK).1 (integrableOn_U ha hK ht),
    moment, ← integral_const_mul, ← integral_add hi (integrableOn_scaled_W ha hK ht)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  dsimp only
  rw [← sub_mul, C_sub_U v (D_pos (s_pos hz) (s_lt_one hz).le ht).ne']
  ring

theorem F_eq_U_integral_one {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    F a r = ∫ z in Ioi (0 : ℝ), U (s z) (beta * r ^ 2) * lambdaDensity a 1 z := by
  simpa only [Real.sqrt_one, one_mul] using F_sqrt_mul_eq_U_integral ha zero_lt_one hr

theorem weight_decomposition {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (b : ℝ) :
    1 - b * F a r =
      b₁ a * ((v - beta * r ^ 2) * moment a 1 1 +
        ∫ z in Ioi (0 : ℝ), s z * (1 - s z) * W (s z) (beta * r ^ 2) * lambdaDensity a 1 z) +
        (b₁ a - b) * F a r := by
  have h := integral_C_sub_U ha zero_lt_one (mul_nonneg beta_pos.le (sq_nonneg r))
  rw [Real.sqrt_mul beta_pos.le, Real.sqrt_sq hr, ← mul_assoc,
    R, ← Real.sqrt_mul (div_pos zero_lt_one beta_pos).le,
    div_mul_cancel₀ _ beta_pos.ne', Real.sqrt_one, one_mul] at h
  rw [← h]
  have hid : b₁ a * (∫ z in Ioi (0 : ℝ), C v (s z) * lambdaDensity a 1 z) = 1 :=
    inv_mul_cancel₀ (integral_C_pos ha zero_lt_one).ne'
  linear_combination -hid

theorem b₁_zero :
    b₁ 0 = (R 1 * (30187 / 64000 + v / 2))⁻¹ := by
  have h₀ : moment 0 1 0 = R 1 := by
    simp [moment_zero_eq le_rfl zero_lt_one]
  have h := moment_recurrence (le_refl (0 : ℝ)) (zero_lt_one : (0 : ℝ) < 1)
  have h₁ := h 0
  have h₂ := h 1
  have h₃ := h 2
  have h₄ := h 3
  have h₅ := h 4
  norm_num at h₁ h₂ h₃ h₄ h₅
  have e₁ : moment 0 1 1 = R 1 / 2 := by linarith
  have e₂ : moment 0 1 2 = 3 * R 1 / 8 := by linarith
  have e₃ : moment 0 1 3 = 5 * R 1 / 16 := by linarith
  have e₄ : moment 0 1 4 = 35 * R 1 / 128 := by linarith
  have e₅ : moment 0 1 5 = 63 * R 1 / 256 := by linarith
  rw [b₁_eq_moments le_rfl, h₀, e₁, e₂, e₃, e₄, e₅]
  congr 1
  ring

end Vortex

end

