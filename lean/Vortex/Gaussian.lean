import Vortex.Spectrum
import Vortex.Duality
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Gaussian duality and the first relative angular momentum

We differentiate the convergent reciprocal-lattice sum on every positive
width interval. Inversion about width 1 gives the exact first moment,
independently of the boundary phases and of the flux.
-/
open SQ SQ.Torus Set Filter
open scoped Real Topology FourierTransform
noncomputable section
namespace Vortex
set_option maxHeartbeats 300000
variable {T : Torus}

def gaussianPair (σ : ℝ) (h : 0 < σ) : RadialPair where
  f := G σ
  g x := σ⁻¹ * G σ⁻¹ x
  cont_f := by unfold G; fun_prop
  cont_g := by unfold G; fun_prop
  decay_f := G_decay h
  decay_g := by
    obtain ⟨C,hC⟩ := G_decay (inv_pos.mpr h)
    refine ⟨σ⁻¹ * C,fun x hx => ?_⟩
    rw [abs_mul, abs_of_pos (inv_pos.mpr h), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC x hx) (inv_pos.mpr h).le
  fourier ξ := by
    simp only [G, ← neg_mul (π * σ), ← neg_mul (π * σ⁻¹)]
    rw [fourier_gaussian_real (mul_pos Real.pi_pos h)]
    have hc : π / (π * σ) = σ⁻¹ := by field_simp
    have he : -(π ^ 2 * ‖ξ‖ ^ 2) / (π * σ) = -(π * σ⁻¹) * ‖ξ‖ ^ 2 := by
      field_simp
    rw [hc, he]

theorem gaussian_duality (u : State T) {σ : ℝ} (h : 0 < σ) :
    spectrum u (G σ) = σ⁻¹ * spectrum u (G σ⁻¹) := by
  have H := diagonal_pairing u (gaussianPair σ h)
  change spectrum u (G σ) = spectrum u (fun x => σ⁻¹ * G σ⁻¹ x) at H
  rw [H, spectrum, spectrum, ← tsum_mul_left]
  exact tsum_congr fun _ => mul_assoc _ _ _

private lemma gauss_dterm (x c t : ℝ) :
    HasDerivAt (fun t => G t x * c) (-π * (x * G t x * c)) t := by
  have H := (((((hasDerivAt_id' t).const_mul π).mul_const x).neg).exp).mul_const c
  refine H.congr_deriv ?_
  simp only [G, Pi.neg_apply]
  ring

private lemma gauss_majorant {x c t s : ℝ} (hs : 0 ≤ x) (hc : |c| ≤ 1) (ht : s ≤ t) :
    ‖-π * (x * G t x * c)‖ ≤ π * (x * G s x) := by
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_mul,
    abs_of_nonneg (mul_nonneg hs (G_pos _ _).le)]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  exact (mul_le_of_le_one_right (mul_nonneg hs (G_pos _ _).le) hc).trans
    (mul_le_mul_of_nonneg_left (G_anti hs ht) hs)

private theorem deriv_on_positive {ι : Type} (x f : ι → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hf : ∀ k, |f k| ≤ 1)
    {σ : ℝ} (hσ : 0 < σ)
    (h₀ : Summable fun k => G σ (x k))
    (h₁ : Summable fun k => x k * G (σ / 2) (x k)) :
    HasDerivAt (fun t => ∑' k, G t (x k) * f k)
      (-π * ∑' k, x k * G σ (x k) * f k) σ := by
  have hc : Summable (fun k => G σ (x k) * f k) := by
    apply Summable.of_norm_bounded h₀
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (G_pos _ _)]
    exact mul_le_of_le_one_right (G_pos _ _).le (hf k)
  have hs : σ ∈ Ioi (σ / 2) := half_lt_self hσ
  have H := hasDerivAt_tsum_of_isPreconnected
    (g := fun k t => G t (x k) * f k)
    (g' := fun k t => -π * (x k * G t (x k) * f k))
    (h₁.mul_left π) isOpen_Ioi isPreconnected_Ioi
    (fun k y _ => gauss_dterm (x k) (f k) y)
    (fun k y hy => gauss_majorant (hx k) (hf k) (le_of_lt hy)) hs hc hs
  exact H.congr_deriv tsum_mul_left

private theorem gaussian_deriv (T : Torus) (f : Label → ℝ) (hf : ∀ k, |f k| ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun t => ∑' k, G t (sk T k) * f k)
      (-π * ∑' k, sk T k * G σ (sk T k) * f k) σ :=
  deriv_on_positive (sk T) f (sk_nonneg T) hf hσ (summable_G T hσ)
    (summable_x_G T (half_pos hσ))

theorem hasDerivAt_theta (T : Torus) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun t => theta T (G t)) (-π * theta T (fun x => x * G σ x)) σ := by
  simpa only [theta,mul_one] using gaussian_deriv T (fun _ => 1) (by simp) hσ

theorem hasDerivAt_gaussian (u : State T) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun t => spectrum u (G t)) (-π * spectrum u (fun x => x * G σ x)) σ :=
  gaussian_deriv T (q u) (fun k => (abs_of_nonneg (q_bounds u k).1).trans_le (q_bounds u k).2) hσ

theorem gaussian_first_moment (u : State T) :
    2 * π * spectrum u (fun x => x * G 1 x) = spectrum u (G 1) := by
  let f := fun t => spectrum u (G t)
  let m := spectrum u (fun x => x * G 1 x)
  have h : HasDerivAt f (-π * m) 1 := hasDerivAt_gaussian u one_pos
  have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-1) 1 := by
    exact ((hasDerivAt_id' (1 : ℝ)).inv one_ne_zero).congr_deriv (by norm_num)
  have h' : HasDerivAt f (-π * m) (1 : ℝ)⁻¹ := by rw [inv_one]; exact h
  have HD := hi.mul (h'.comp 1 hi)
  have he : f =ᶠ[𝓝 1] (fun t : ℝ => t⁻¹) * (f ∘ fun t : ℝ => t⁻¹) := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with t ht
    exact gaussian_duality u ht
  have hx := h.unique (HD.congr_of_eventuallyEq he)
  simp only [Function.comp_apply, inv_one] at hx
  change 2 * π * m = f 1
  linarith

/-- Equation (tidentity) in the normalization t = β r². -/
theorem t_identity (u : State T) (β : ℝ) :
    spectrum u (fun x => (β * x) * G 1 x) = β / (2 * π) * spectrum u (G 1) := by
  have hh : spectrum u (fun x => (β * x) * G 1 x) =
      β * spectrum u (fun x => x * G 1 x) := by
    simp only [spectrum, mul_assoc, tsum_mul_left]
  rw [hh, ← gaussian_first_moment u, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

end Vortex
