import Vortex.SeriesUnique
import ExactEnergy.PlaneMoments
import ExactIntegration.Pseudopotential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Relative angular momentum channels

The Gaussian generating function for the normalized pair densities
determines the Fourier transform of every channel by uniqueness of
power series on a one-sided neighborhood of zero.
-/

open MeasureTheory Filter Real Set
open scoped FourierTransform InnerProductSpace
noncomputable section
namespace Vortex
set_option maxHeartbeats 650000

/-- Normalized relative-coordinate density in angular momentum channel j. -/
def pairChannel (j : ℕ) (y : ℂ) : ℝ :=
  (π/2)^j / (2 * j.factorial) * (‖y‖^(2*j) * exp (-(π/2) * ‖y‖^2))

theorem pairChannel_nonneg (j : ℕ) (y : ℂ) : 0 ≤ pairChannel j y := by
  unfold pairChannel
  positivity

theorem pairChannel_integrable (j : ℕ) : Integrable (pairChannel j) :=
  (integrable_gaussian_moment j (by positivity : 0 < π/2)).const_mul _

theorem pairChannel_integral (j : ℕ) : (∫ y : ℂ, pairChannel j y) = 1 := by
  unfold pairChannel
  rw [integral_const_mul, integral_gaussian_moment j (by positivity), pow_succ]
  field_simp

private theorem channel_sum (t : ℝ) (y : ℂ) :
    HasSum (fun j => pairChannel j y * t^j)
      (2⁻¹ * exp (-(π/2*(1-t)) * ‖y‖^2)) := by
  have hh : HasSum (fun j : ℕ => (π/2 * ‖y‖^2 * t)^j / j.factorial)
      (exp (π/2 * ‖y‖^2 * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h := hh.mul_left (2⁻¹ * exp (-(π/2) * ‖y‖^2))
  rw [mul_assoc (2⁻¹:ℝ) _ (exp _), ← Real.exp_add,
      show -(π/2) * ‖y‖^2 + π/2 * ‖y‖^2 * t = -(π/2*(1-t)) * ‖y‖^2 by ring] at h
  refine h.congr_fun fun j => ?_
  rw [pairChannel, pow_mul, mul_pow, mul_pow]
  ring

private theorem complex_gaussian_fourier {A : ℝ} (hA : 0 < A) (ξ : ℂ) :
    𝓕 (fun y : ℂ => (exp (-A * ‖y‖^2) : ℂ)) ξ =
      ((π/A * exp (-(π^2 * ‖ξ‖^2) / A) : ℝ) : ℂ) := by
  have he : (fun y : ℂ => (exp (-A * ‖y‖^2) : ℂ)) =
      fun y : ℂ => Complex.exp (-(A:ℂ) * (‖y‖:ℂ)^2) := by
    funext y
    push_cast
    rfl
  have hrank : (Module.finrank ℝ ℂ : ℂ)/2 = 1 := by
    rw [Complex.finrank_real_complex]
    norm_num
  rw [he, fourier_gaussian_innerProductSpace (b := (A:ℂ)) (by simpa using hA),
      hrank, Complex.cpow_one]
  push_cast
  ring_nf

private def channelPhase (ξ y : ℂ) := Complex.exp (((-2*π*⟪y,ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)

private theorem channel_integral_sum {t : ℝ} (ht : 0 < t) (ht' : t < 1) (ξ : ℂ) :
    HasSum (fun j => 𝓕 (fun y : ℂ => (pairChannel j y : ℂ)) ξ * ((t^j : ℝ) : ℂ))
      (((2⁻¹:ℝ):ℂ) * 𝓕 (fun y : ℂ => (exp (-(π/2*(1-t)) * ‖y‖^2) : ℂ)) ξ) := by
  let A := π/2 * (1-t)
  let F (j : ℕ) (y : ℂ) := channelPhase ξ y * ((pairChannel j y * t^j : ℝ) : ℂ)
  have hi : Integrable (fun y : ℂ => 2⁻¹ * exp (-A * ‖y‖^2)) := by
    apply Integrable.const_mul
    have hA : 0 < A := mul_pos (by positivity) (sub_pos.mpr ht')
    simpa using integrable_gaussian_moment 0 hA
  have hs : HasSum (fun j => ∫ y : ℂ, F j y)
      (∫ y : ℂ, channelPhase ξ y * ((2⁻¹ * exp (-A * ‖y‖^2) : ℝ) : ℂ)) := by
    refine hasSum_integral_of_dominated_convergence (fun j y => pairChannel j y * t^j)
      ?_ ?_ ?_ ?_ ?_
    · intro j
      apply Continuous.aestronglyMeasurable
      unfold F channelPhase pairChannel
      fun_prop
    · intro j
      refine Eventually.of_forall fun y => ?_
      have h := pairChannel_nonneg j y
      dsimp only [F, channelPhase]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · exact Eventually.of_forall fun y => (channel_sum t y).summable
    · simp_rw [fun y => (channel_sum t y).tsum_eq]
      exact hi
    · exact Eventually.of_forall fun y =>
        (Complex.hasSum_ofReal.mpr (channel_sum t y)).mul_left _
  have he : (∫ y : ℂ, channelPhase ξ y * ((2⁻¹ * exp (-A * ‖y‖^2) : ℝ) : ℂ)) =
      ((2⁻¹ : ℝ) : ℂ) * 𝓕 (fun y : ℂ => (exp (-A * ‖y‖^2) : ℂ)) ξ := by
    rw [Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [channelPhase, Complex.ofReal_mul, smul_eq_mul]
    ring
  rw [he] at hs
  refine hs.congr_fun fun j => ?_
  rw [Real.fourier_eq', ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [F, channelPhase, Complex.ofReal_mul, smul_eq_mul, mul_assoc]

private theorem channel_transform_sum {t : ℝ} (ht : 0 < t) (ht' : t < 1) (ξ : ℂ) :
    HasSum (fun j => 𝓕 (fun y : ℂ => (pairChannel j y : ℂ)) ξ * ((t^j : ℝ) : ℂ))
      (((1-t)⁻¹ * exp (-(2*π*‖ξ‖^2)/(1-t)) : ℝ) : ℂ) := by
  have h := channel_integral_sum ht ht' ξ
  have hu := sub_pos.mpr ht'
  rw [complex_gaussian_fourier (by positivity), ← Complex.ofReal_mul, ← mul_assoc,
    show (2⁻¹:ℝ) * (π/(π/2*(1-t))) = (1-t)⁻¹ by field_simp,
    show -(π^2 * ‖ξ‖^2)/(π/2*(1-t)) = -(2*π*‖ξ‖^2)/(1-t) by field_simp] at h
  exact h

private theorem channel_laguerre_sum {t : ℝ} (ht : 0 < t) (ht' : t < 1) (x : ℝ) :
    HasSum (fun j => (exp (-x) * laguerre j x) * t^j) ((1-t)⁻¹ * exp (-x/(1-t))) := by
  have h := (hasSum_laguerre ht.le ht' x).mul_left (exp (-x))
  have hu := sub_pos.mpr ht'
  rw [mul_left_comm (exp (-x)), ← Real.exp_add,
      show -x + -x*t/(1-t) = -x/(1-t) by field_simp; ring] at h
  exact h.congr_fun fun _ => mul_assoc _ _ _

/-- The Fourier transform in the normalization of the thin-layer interaction. -/
theorem pairChannel_fourier (j : ℕ) (ξ : ℂ) :
    𝓕 (fun y : ℂ => (pairChannel j y : ℂ)) ξ =
      ((exp (-(2*π*‖ξ‖^2)) * laguerre j (2*π*‖ξ‖^2) : ℝ) : ℂ) := by
  let f (j : ℕ) := 𝓕 (fun y : ℂ => (pairChannel j y : ℂ)) ξ
  let x := 2*π*‖ξ‖^2
  have hr : (fun k => (f k).re) = fun k => exp (-x) * laguerre k x := by
    refine power_series_unique (show (0:ℝ) < 1 by norm_num) fun t ht ht' =>
      ⟨_, ?_, channel_laguerre_sum ht ht' x⟩
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      using Complex.hasSum_re (channel_transform_sum ht ht' ξ)
  have hi : (fun k => (f k).im) = fun _ => 0 := by
    refine power_series_unique (show (0:ℝ) < 1 by norm_num) fun t ht ht' => ⟨0, ?_, ?_⟩
    · simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
        using Complex.hasSum_im (channel_transform_sum ht ht' ξ)
    · simp
  exact Complex.ext (congrFun hr j) (congrFun hi j)

private theorem polar_scale (g : ℝ → ℝ) :
    2 * (∫ ξ : ℂ, g (2*π*‖ξ‖^2)) = ∫ x in Ioi (0:ℝ), g x := by
  have h : (∫ ξ : ℂ, g (2*π*‖ξ‖^2)) =
      (∫ r in Ioi (0:ℝ), r * g (2*π*r^2)) * (2*π) := by
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    have e : (∫ _ in Ioo (-π) π, (1:ℝ)) = 2*π := by
      rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        volume_real_Ioo_of_le (by linarith [pi_pos]), smul_eq_mul]
      ring
    calc
      _ = (∫ r in Ioi (0:ℝ), r * g (2*π*r^2)) * (∫ _ in Ioo (-π) π, (1:ℝ)) := by
        rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
        simp only [Complex.norm_polarCoord_symm, sq_abs, smul_eq_mul, mul_one]
      _ = _ := by rw [e]
  have hu := integral_comp_mul_left_Ioi' g 0 two_pi_pos
  rw [mul_zero,smul_eq_mul] at hu
  rw [h, ← hu, ← integral_comp_rpow_Ioi_of_pos (show (0:ℝ) < 2 by norm_num)
    (g := fun x => g (2*π*x))]
  simp only [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul]
  simp_rw [mul_assoc 2 _ (g _), integral_const_mul]
  ring

private theorem channel_moment_integrable (b : ℝ) (k : ℕ) :
    Integrable (fun ξ : ℂ =>
      ‖ξ‖^(2*k) * exp (-(2*π)*‖ξ‖^2) * (1-b*‖ξ‖)) := by
  have hm (n : ℕ) := integrable_gaussian_moment n two_pi_pos
  apply Integrable.mono' (((hm k).mul_const (1+|b|)).add ((hm (k+1)).mul_const |b|))
  · apply Continuous.aestronglyMeasurable
    fun_prop
  refine Eventually.of_forall fun ξ => ?_
  dsimp only [Pi.add_apply]
  have h : |1-b*‖ξ‖| ≤ 1+|b|+|b| * ‖ξ‖^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg (norm_nonneg _)]
    nlinarith [mul_nonneg (abs_nonneg b) (sq_nonneg (‖ξ‖-1/2)), abs_nonneg b]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ ‖ξ‖^(2*k) * exp (-(2*π)*‖ξ‖^2)), Nat.mul_succ, pow_add]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  ring

theorem channelPotential_integrable (b : ℝ) (j : ℕ) :
    Integrable (fun ξ : ℂ =>
      (𝓕 (fun y : ℂ => (pairChannel j y : ℂ)) ξ).re * (1 - b * ‖ξ‖)) := by
  have hi := integrable_finsetSum (Finset.range (j+1)) fun k _ =>
    (channel_moment_integrable b k).const_mul ((j.choose k : ℝ) * (-(2*π))^k / k.factorial)
  refine hi.congr (Eventually.of_forall fun ξ => ?_)
  simp only [pairChannel_fourier, Complex.ofReal_re, laguerre, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_mul, ← neg_mul (2*π) (‖ξ‖^2), mul_pow (-(2*π)) (‖ξ‖^2)]
  ring

/-- Matrix element in Fourier variables. The factor 2 is a common scale
that sets the contact interaction in channel zero to 1. -/
def channelPotential (b : ℝ) (j : ℕ) :=
  2 * ∫ ξ : ℂ, (𝓕 (fun y : ℂ => (pairChannel j y : ℂ)) ξ).re * (1 - b * ‖ξ‖)

theorem channelPotential_eq (b : ℝ) (j : ℕ) :
    channelPotential b j =
      ∫ x in Ioi (0:ℝ), exp (-x) * laguerre j x * (1 - b * √(x/(2*π))) := by
  unfold channelPotential
  rw [← polar_scale (fun x => exp (-x) * laguerre j x * (1 - b * √(x/(2*π))))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [pairChannel_fourier, Complex.ofReal_re, mul_div_cancel_left₀ _ two_pi_pos.ne',
    Real.sqrt_sq (norm_nonneg _)]

theorem channelPotential_zero (b : ℝ) : channelPotential b 0 = V₀ b := by
  simp [channelPotential_eq, laguerre, V₀]

theorem channelPotential_two (b : ℝ) : channelPotential b 2 = V₂ b := by
  have he (x : ℝ) : laguerre 2 x = 1-2*x+x^2/2 := by
    norm_num [laguerre, Finset.sum_range_succ, Nat.choose, Nat.factorial]
    ring
  simp only [channelPotential_eq, he, V₂]

theorem channelPotential_ratio (b : ℝ) :
    channelPotential b 2 / channelPotential b 0 = b / (8 * (2*√2-b)) := by
  rw [channelPotential_two, channelPotential_zero, pseudopotential_ratio]

end Vortex
