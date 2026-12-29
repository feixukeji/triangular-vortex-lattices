import ExactFourier.Angular
import ExactEnergy.Submean
import ExactEnergy.PlaneMoments

/-!
# Relative angular masses and their Gaussian moments

The terms of the angular Parseval expansion are nonnegative. Their pointwise
sum is an integrable angular mean, allowing integration on the whole plane.
The Gaussian moments produce the factorial normalization of each coefficient.
-/

open SQ SQ.Torus MeasureTheory Set TriangularVortexLattices.ExactEnergy
open scoped Real ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 700000

variable {T : Torus}

/-- Squared norm of the Taylor coefficient in the relative displacement. -/
def relativeWeight (u : State T) (j : ℕ) (z : ℂ) :=
  Real.exp (-2 * π * ‖z‖ ^ 2) * ‖iteratedDeriv j (relPair u z) 0 / (j.factorial : ℂ)‖ ^ 2

/-- Angular momentum mass in the normalization of the Laguerre expansion. -/
def relativeMass (u : State T) (j : ℕ) :=
  (j.factorial : ℝ) * (1 / (2 * π)) ^ j * cellAvg T.ω (relativeWeight u j)

lemma relativeWeight_nonneg (u : State T) (j : ℕ) (z : ℂ) : 0 ≤ relativeWeight u j z :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

lemma relativeWeight_continuous (u : State T) (j : ℕ) : Continuous (relativeWeight u j) :=
  Continuous.mul (show Continuous (fun z : ℂ => Real.exp (-2 * π * ‖z‖ ^ 2)) by fun_prop)
    ((relPair_coeff_continuous u j).norm.pow 2)

theorem relativeMass_nonneg (u : State T) (j : ℕ) : 0 ≤ relativeMass u j := by
  apply mul_nonneg (by positivity : 0 ≤ (j.factorial : ℝ) * (1 / (2 * π)) ^ j)
  apply intervalIntegral.integral_nonneg zero_le_one
  intro s _
  apply intervalIntegral.integral_nonneg zero_le_one
  exact fun _ _ => relativeWeight_nonneg _ _ _

theorem relativeMass_zero_of_deriv (u : State T) {j : ℕ}
    (h : ∀ z, iteratedDeriv j (relPair u z) 0 = 0) : relativeMass u j = 0 := by
  simp [relativeMass, cellAvg, relativeWeight, h]

theorem relativeMass_odd (u : State T) {j : ℕ} (hj : Odd j) : relativeMass u j = 0 :=
  relativeMass_zero_of_deriv u (fun z => relPair_odd_vanish u z hj)

/-- Integrate nonnegative summands when their pointwise sum is integrable. -/
lemma hasSum_integral_nonnegative {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {f : α → ℝ} (hi : Integrable f μ)
    (hm : ∀ j, AEStronglyMeasurable (F j) μ) (hn : ∀ j a, 0 ≤ F j a)
    (hs : ∀ a, HasSum (fun j => F j a) (f a)) :
    HasSum (fun j => ∫ a, F j a ∂μ) (∫ a, f a ∂μ) := by
  apply hasSum_integral_of_dominated_convergence F hm
  · intro j
    exact Filter.Eventually.of_forall fun a => (Real.norm_of_nonneg (hn j a)).le
  · exact Filter.Eventually.of_forall fun a => (hs a).summable
  · simp_rw [fun a => (hs a).tsum_eq]
    exact hi
  · exact Filter.Eventually.of_forall hs

private lemma relPair_density (u : State T) (z y : ℂ) :
    ‖relPair u z (y / 2)‖ ^ 2 =
      pairDensity u.u.fn z y * Real.exp (2 * π * ‖z‖ ^ 2 + π / 2 * ‖y‖ ^ 2) := by
  rw [relPair_norm, pairDensity, density, density, norm_mul, mul_pow, norm_div, Complex.norm_ofNat]
  ring_nf

private lemma pair_angular_sum (u : State T) (z y : ℂ) (c : ℝ) :
    HasSum (fun j => (relativeWeight u j z * (1 / 4) ^ j) *
      (‖y‖ ^ (2 * j) * Real.exp (-(c + π / 2) * ‖y‖ ^ 2)))
      (Real.circleAverage (fun w => pairDensity u.u.fn z (w * y) *
        Real.exp (-c * ‖w * y‖ ^ 2)) 0 1) := by
  let a := Real.exp (-2 * π * ‖z‖ ^ 2) * Real.exp (-(c + π / 2) * ‖y‖ ^ 2)
  have he : Real.circleAverage (fun w => pairDensity u.u.fn z (w * y) *
      Real.exp (-c * ‖w * y‖ ^ 2)) 0 1 =
      a * Real.circleAverage (fun w => ‖relPair u z (w * (y / 2))‖ ^ 2) 0 1 := by
    rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
    apply Real.circleAverage_congr_sphere
    intro w hw
    have hn : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
    dsimp only
    rw [smul_eq_mul, ← mul_div_assoc, relPair_density, mul_left_comm a, norm_mul, hn, one_mul]
    unfold a
    rw [← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [he]
  apply ((relPair_circle_parseval u z (y / 2)).mul_left a).congr_fun
  intro j
  have hh : ‖y / 2‖ ^ (2 * j) = (1 / 4 : ℝ) ^ j * ‖y‖ ^ (2 * j) := by
    rw [norm_div, Complex.norm_ofNat, pow_mul, pow_mul, ← mul_pow]
    congr 1
    ring
  rw [hh]
  unfold a relativeWeight
  ring

private lemma moment_factor {t : ℝ} (ht : 0 < t) (j : ℕ) (r : ℝ) :
    r * (1 / 4) ^ j * (π * j.factorial / (π / (2 * t)) ^ (j + 1)) =
      2 * t * ((j.factorial : ℝ) * (1 / (2 * π)) ^ j * r * t ^ j) := by
  have hp := Real.pi_pos
  let A := π / (2 * t)
  have he : π / A = 2 * t := by unfold A; field_simp
  have he' : (1 / 4) / A = 1 / (2 * π) * t := by unfold A; field_simp; norm_num
  calc
    _ = π / A * ((j.factorial : ℝ) * ((1 / 4) / A) ^ j * r) := by
      rw [div_pow (1 / 4 : ℝ) A, pow_succ]
      unfold A
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [he, he', mul_pow]; ring

/-- Gaussian transform of the entire pair at a given centre. -/
theorem pair_gaussian_series (u : State T) (z : ℂ) {t c : ℝ} (ht : 0 < t)
    (hc : 0 < c) (he : c + π / 2 = π / (2 * t)) :
    HasSum (fun j => 2 * t * ((j.factorial : ℝ) * (1 / (2 * π)) ^ j *
      relativeWeight u j z * t ^ j))
      (∫ y : ℂ, pairDensity u.u.fn z y * Real.exp (-c * ‖y‖ ^ 2)) := by
  have hu := continuous_fn u.u
  obtain ⟨M,hM⟩ := bounded_fn u.u
  obtain ⟨hi,hi'⟩ := integral_rotations (by unfold pairDensity; fun_prop)
    (integrable_pairDensity hu hM hc z)
  let F (j : ℕ) (y : ℂ) := (relativeWeight u j z * (1 / 4) ^ j) *
    (‖y‖ ^ (2 * j) * Real.exp (-(c + π / 2) * ‖y‖ ^ 2))
  have hs := hasSum_integral_nonnegative (F := F) hi
    (fun _ => Continuous.aestronglyMeasurable (by unfold F; fun_prop))
    (fun j y => by have := relativeWeight_nonneg u j z; unfold F; positivity)
    (fun y => pair_angular_sum u z y c)
  rw [← hi']
  apply hs.congr_fun
  intro j
  unfold F
  rw [integral_const_mul, he, integral_gaussian_moment j (by positivity), moment_factor ht]

end
end Vortex
