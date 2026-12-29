import ExactFourier.Relative
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.MeanValue

/-!
# Parseval on circles for entire relative waves

The Taylor series converges absolutely on every fixed circle. Integrating it
twice against the angular characters computes the circle mean of its squared
norm. The same integral representation gives the continuity of the coefficients
as the centre of the relative wave varies.
-/

open MeasureTheory Set SQ SQ.Torus
open scoped Real ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 750000

private def phase (θ : ℝ) := Complex.exp (θ * Complex.I)

private lemma phase_norm (θ : ℝ) : ‖phase θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma phase_integral (i j : ℕ) :
    (∫ θ in Ioc (0 : ℝ) (2 * π), phase θ ^ i * conj (phase θ ^ j)) =
      if i = j then ((2 * π : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  split
  · rename_i he
    subst j
    simp only [Complex.mul_conj', norm_pow, phase_norm]
    simp
  · rename_i he
    let a : ℂ := ((i : ℂ) - j) * Complex.I
    have ha : a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he)) Complex.I_ne_zero
    have heq (θ : ℝ) : phase θ ^ i * conj (phase θ ^ j) = Complex.exp (a * θ) := by
      rw [phase, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj,
        ← Complex.exp_add]
      simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I, a]
      congr 1
      ring
    have hh : a * ((2 * π : ℝ) : ℂ) = (((i : ℤ) - j : ℤ) : ℂ) * (2 * π * Complex.I) := by
      unfold a
      push_cast
      ring
    simp_rw [heq]
    rw [integral_exp_mul_complex ha, hh, Complex.exp_int_mul_two_pi_mul_I]
    simp

private def tc (f : ℂ → ℂ) (t : ℂ) (j : ℕ) :=
  iteratedDeriv j f 0 / (j.factorial : ℂ) * t ^ j

private lemma taylor_phase {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t : ℂ) (θ : ℝ) :
    HasSum (fun j => tc f t j * phase θ ^ j) (f (phase θ * t)) := by
  apply (Complex.hasSum_taylorSeries_of_entire hf 0 (phase θ * t)).congr_fun
  intro j
  rw [tc, smul_eq_mul, smul_eq_mul, sub_zero, mul_pow]
  ring

private lemma taylor_norm {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t : ℂ) :
    Summable (fun j => ‖tc f t j‖) := by
  simpa only [norm_mul, norm_pow, phase_norm, one_pow, mul_one] using
    (taylor_phase hf t 0).summable.norm

private lemma integral_taylor_pair {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (t : ℂ) {g : ℝ → ℂ} (hg : Continuous g) :
    HasSum (fun j => ∫ θ in Ioc (0 : ℝ) (2 * π), tc f t j * phase θ ^ j * conj (g θ))
      (∫ θ in Ioc (0 : ℝ) (2 * π), f (phase θ * t) * conj (g θ)) := by
  apply hasSum_integral_of_dominated_convergence (fun j θ => ‖tc f t j‖ * ‖g θ‖)
  · intro j
    apply Continuous.aestronglyMeasurable
    unfold phase
    fun_prop
  · intro j
    exact Filter.Eventually.of_forall fun θ => by
      simp [norm_pow, phase_norm]
  · exact Filter.Eventually.of_forall fun θ => (taylor_norm hf t).mul_right _
  · simp_rw [tsum_mul_right]
    exact (hg.norm.integrableOn_Ioc.const_mul _)
  · exact Filter.Eventually.of_forall fun θ => (taylor_phase hf t θ).mul_right _

private lemma integral_taylor_coeff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (t : ℂ) (j : ℕ) :
    (∫ θ in Ioc (0 : ℝ) (2 * π), f (phase θ * t) * conj (phase θ ^ j)) =
      tc f t j * ((2 * π : ℝ) : ℂ) := by
  have hh := integral_taylor_pair hf t (g := fun θ => phase θ ^ j) (by unfold phase; fun_prop)
  apply hh.unique
  apply (hasSum_ite_eq j _).congr_fun
  intro i
  simp_rw [mul_assoc, integral_const_mul, phase_integral]
  split <;> simp_all

theorem entire_circle_coeff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (j : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * π),
      f (Complex.exp (θ * Complex.I)) * conj (Complex.exp (θ * Complex.I) ^ j)) =
      iteratedDeriv j f 0 / (j.factorial : ℂ) * ((2 * π : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simpa only [phase,tc,one_pow,mul_one] using integral_taylor_coeff hf 1 j

theorem entire_circle_parseval (f : ℂ → ℂ) (hf : Differentiable ℂ f) (t : ℂ) :
    HasSum (fun j : ℕ => ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ ^ 2 * ‖t‖ ^ (2 * j))
      (Real.circleAverage (fun w => ‖f (w * t)‖ ^ 2) 0 1) := by
  have hh := integral_taylor_pair hf t (g := fun θ => f (phase θ * t))
    (hf.continuous.comp (by unfold phase; fun_prop))
  have he (j : ℕ) :
      (∫ θ in Ioc (0 : ℝ) (2 * π), tc f t j * phase θ ^ j * conj (f (phase θ * t))) =
        (((2 * π) * ‖tc f t j‖ ^ 2 : ℝ) : ℂ) := by
    have hw := congrArg (starRingEnd ℂ) (integral_taylor_coeff hf t j)
    rw [← integral_conj, map_mul, Complex.conj_ofReal] at hw
    simp only [map_mul, starRingEnd_self_apply] at hw
    simp_rw [mul_assoc, integral_const_mul]
    rw [show (fun θ => phase θ ^ j * conj (f (phase θ * t))) =
        (fun θ => conj (f (phase θ * t)) * phase θ ^ j) from funext fun θ => mul_comm _ _,
      hw, ← mul_assoc, Complex.mul_conj', mul_comm]
    push_cast
    ring
  have hsum : HasSum (fun j => (2 * π) * ‖tc f t j‖ ^ 2)
      (∫ θ in Ioc (0 : ℝ) (2 * π), ‖f (phase θ * t)‖ ^ 2) := by
    apply Complex.hasSum_ofReal.mp
    rw [← integral_complex_ofReal]
    simp_rw [he, Complex.mul_conj', ← Complex.ofReal_pow] at hh
    exact hh
  rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [circleMap_zero, Complex.ofReal_one, one_mul]
  unfold phase at hsum
  apply (hsum.mul_left (2 * π)⁻¹).congr_fun
  intro j
  rw [inv_mul_cancel_left₀ Real.two_pi_pos.ne', tc, norm_mul, mul_pow, norm_pow,
    ← pow_mul, Nat.mul_comm]

variable {T : Torus}

theorem relPair_circle_parseval (u : State T) (z t : ℂ) :
    HasSum (fun j : ℕ => ‖iteratedDeriv j (relPair u z) 0 / (j.factorial : ℂ)‖ ^ 2 *
      ‖t‖ ^ (2 * j)) (Real.circleAverage (fun w => ‖relPair u z (w * t)‖ ^ 2) 0 1) :=
  entire_circle_parseval _ (relPair_entire u z) t

private theorem coeff_continuous (A : ℂ → ℂ → ℂ) (hA : Continuous (Function.uncurry A))
    (hB : ∀ z, Differentiable ℂ (A z)) (j : ℕ) :
    Continuous (fun z => iteratedDeriv j (A z) 0 / (j.factorial : ℂ)) := by
  let F (z : ℂ) (θ : ℝ) := A z (phase θ * 1) * conj (phase θ ^ j)
  have hc : Continuous (Function.uncurry F) := by
    have hh := hA.comp (show Continuous (fun w : ℂ × ℝ => (w.1,phase w.2 * 1)) by
      unfold phase; fun_prop)
    exact hh.mul (show Continuous (fun w : ℂ × ℝ => conj (phase w.2 ^ j)) by
      unfold phase; fun_prop)
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 (2 * π)
  have hn : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  have he (z : ℂ) : (∫ θ in (0 : ℝ)..(2 * π), F z θ) =
      iteratedDeriv j (A z) 0 / (j.factorial : ℂ) * ((2 * π : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have ht := integral_taylor_coeff (hB z) 1 j
    rw [tc, one_pow, mul_one] at ht
    exact ht
  simp_rw [he] at hi
  simpa only [mul_div_cancel_right₀ _ hn] using hi.div_const ((2 * π : ℝ) : ℂ)

theorem relPair_coeff_continuous (u : State T) (j : ℕ) :
    Continuous (fun z => iteratedDeriv j (relPair u z) 0 / (j.factorial : ℂ)) :=
  coeff_continuous (relPair u) (relPair_continuous u) (relPair_entire u) j

end
end Vortex
