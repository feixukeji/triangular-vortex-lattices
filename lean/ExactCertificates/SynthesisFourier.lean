import ExactCertificates.Synthesis

/-!
# Fourier transformation of the actual infinite correction

All restored columns share one radial Gaussian majorant. The absolute
integrals of the weighted columns therefore form a summable series,
which justifies termwise Fourier transformation for arbitrary ℓ¹ data.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open MeasureTheory SQ Spectrum Filter
open scoped Real FourierTransform
namespace Interpolation

private def rate₀ := π*h*beta

private theorem rate₀_pos : 0 < rate₀ :=
  mul_pos (mul_pos Real.pi_pos (by norm_num [h])) beta_pos

private theorem restore_eq (f : ℝ → ℝ) (s : ℝ) :
    restore f s = Real.exp (-rate₀*s) * f (beta*s) := by
  rw [restore, rate₀, show -(π*h)*(beta*s) = -(π*h*beta)*s by ring]

private theorem restore_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (restore f) := by
  unfold restore
  fun_prop

private theorem restore_decay {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ {t : ℝ}, 0 ≤ t → |f t| ≤ M) :
    ∃ C, ∀ s, 0 ≤ s → |restore f s| ≤ C/(1+s)^2 := by
  obtain ⟨C,hC⟩ := exp_le_quad rate₀_pos
  refine ⟨C*M,fun s hs => ?_⟩
  rw [restore_eq, abs_mul, abs_of_pos (Real.exp_pos _), mul_div_right_comm]
  exact mul_le_mul (hC s hs) (hf (mul_nonneg beta_pos.le hs)) (abs_nonneg _)
    ((Real.exp_pos _).le.trans (hC s hs))

private def character (ξ x : Plane) :=
  Complex.exp ((-2 * π * inner ℝ x ξ : ℝ) * Complex.I)

private theorem character_norm (ξ x : Plane) : ‖character ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem transform_formula (f : ℝ → ℝ) (ξ : Plane) :
    𝓕 (fun x : Plane => (f (‖x‖^2) : ℂ)) ξ = ∫ x, character ξ x * f (‖x‖^2) := by
  rw [Real.fourier_eq']
  rfl

private def term (a : Index → ℝ) (ξ : Plane) (i : Index) (x : Plane) :=
  character ξ x * restore (D i) (‖x‖^2) * (a i:ℂ)

private theorem term_estimate (a : Index → ℝ) (ξ : Plane) (i : Index) (x : Plane) :
    ‖term a ξ i x‖ ≤ (408*|a i|) * Real.exp (-rate₀*‖x‖^2) := by
  rw [term, norm_mul, norm_mul, character_norm, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    restore_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h := (D_control i).positive_bound (mul_nonneg beta_pos.le (sq_nonneg ‖x‖))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
    (abs_nonneg _)).trans_eq (by ring)

private theorem term_int (a : Index → ℝ) (ξ : Plane) (i : Index) : Integrable (term a ξ i) := by
  refine ((integrable_gaussian_plane rate₀_pos).const_mul (408*|a i|)).mono' ?_
    (Eventually.of_forall (term_estimate a ξ i))
  have h := restore_continuous ((D_control i).smooth 0).continuous
  exact (by unfold term character; fun_prop : Continuous (term a ξ i)).aestronglyMeasurable

private theorem term_integral (a : Index → ℝ) (ξ : Plane) (i : Index) :
    (∫ x, term a ξ i x) = (restore (G i) (‖ξ‖^2):ℂ) * a i := by
  have h : FourierRelated (D i) (G i) := column_fourier _ _
  unfold term
  rw [integral_mul_const, ← transform_formula, h ξ]

private theorem restored_sum (a : Index → ℝ) (F : Family) (s : ℝ) :
    (∑' i, (restore (F i) s:ℂ) * a i) = (restore (synthesis a F) s:ℂ) := by
  simp only [restore, synthesis, Complex.ofReal_mul, Complex.ofReal_tsum, mul_assoc, tsum_mul_left]

variable {a : Index → ℝ} {K : ℝ}

private theorem integrals_summable (ha : HasSum (fun i => |a i|) K) (ξ : Plane) :
    Summable (fun i => ∫ x, ‖term a ξ i x‖) := by
  let C := ∫ x : Plane, Real.exp (-rate₀*‖x‖^2)
  apply ((ha.summable.mul_left 408).mul_right C).of_nonneg_of_le
    (fun i => integral_nonneg fun x => norm_nonneg _)
  intro i
  exact (integral_mono (term_int a ξ i).norm
    ((integrable_gaussian_plane rate₀_pos).const_mul _) (term_estimate a ξ i)).trans_eq
      (integral_const_mul _ _)

theorem synthesis_fourier (ha : HasSum (fun i => |a i|) K) :
    FourierRelated (synthesis a D) (synthesis a G) := by
  intro ξ
  rw [transform_formula, ← restored_sum]
  simp_rw [← term_integral a ξ]
  rw [integral_tsum_of_summable_integral_norm (term_int a ξ) (integrals_summable ha ξ)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [term, mul_assoc, tsum_mul_left, restored_sum])

/-- A Poisson-compatible Fourier pair for the full correction. -/
def synthesisPair (ha : HasSum (fun i => |a i|) K) : RadialPair where
  f := restore (synthesis a D)
  g := restore (synthesis a G)
  cont_f := restore_continuous (synthesis_smooth ha D_control 0).continuous
  cont_g := restore_continuous (synthesis_smooth ha G_control 0).continuous
  decay_f := restore_decay (synthesis_positive ha D_control)
  decay_g := restore_decay (synthesis_positive ha G_control)
  fourier := synthesis_fourier ha

end Interpolation
end
end TriangularVortexLattices.ExactCertificates
