import Mathlib.Analysis.Complex.ExponentialBounds
import ExactIntegration.QuadratureProfiles

/-!
# Explicit rational integration errors

The envelope applies to every derivative order, including the order-zero
values and first derivatives used in the finite interpolation matrix.
-/

noncomputable section
namespace TriangularVortexLattices.ExactCertificates.Quadrature
open MeasureTheory Metric Spectrum
open scoped Real

open Pole

theorem poleMajorant_le : poleMajorant ≤ 12 := by
  have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
  unfold poleMajorant
  linarith [Real.pi_lt_d4]

theorem growth_le : growth ≤ 3000 := by
  calc
    growth ≤ Real.exp ((8:ℕ)*1) := by
      unfold growth
      rw [Real.exp_le_exp]
      norm_num
      linarith [Real.pi_lt_d4]
    _ ≤ (2.719:ℝ)^8 := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ 3000 := by norm_num

def rationalError (dual : Bool) (k : ℕ) : ℝ :=
  (1440 * 12 * 3000 * (if dual then 4 * 16^k else 3000 * 3^k)) / 10^34

theorem bandError_le (dual : Bool) (k : ℕ) : bandError dual k ≤ rationalError dual k := by
  have hw : waveMajorant dual k ≤ (if dual then 4 * 16^k else 3000 * 3^k) := by
    cases dual
    · exact mul_le_mul_of_nonneg_right growth_le (by positivity)
    · exact le_rfl
  have hw' : 0 ≤ waveMajorant dual k := by
    cases dual <;> simp only [waveMajorant, growth, Bool.false_eq_true, ite_false, ite_true] <;> positivity
  unfold bandError diskBound rationalError
  rw [← mul_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left poleMajorant_le (by norm_num))
      growth_le (by unfold growth; positivity) (by positivity)) hw hw' (by positivity)) (by positivity)

theorem band_derivative_rational (dual : Bool) (j : Order) (k : ℕ) {n : ℤ} {t : ℝ}
    (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85) :
    |iteratedDeriv k (if dual then poleDual j n else poleColumn j n) t -
      (bandSum dual j n t k).re| ≤ rationalError dual k :=
  (band_derivative_error dual j k hn hn' ht ht').trans (bandError_le dual k)

theorem band_taylor_error (dual : Bool) (j : Order) (k : ℕ) {n : ℤ} {t : ℝ}
    (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85) :
    |iteratedDeriv k (if dual then poleDual j n else poleColumn j n) t / k.factorial -
      (bandSum dual j n t k).re / k.factorial| ≤ rationalError dual k / k.factorial := by
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ k.factorial)]
  exact div_le_div_of_nonneg_right (band_derivative_rational dual j k hn hn' ht ht') (by positivity)

theorem combined_jet_error (j : Order) {k : ℕ} (hk : k ≤ 1) {n : ℤ} {t σ : ℝ}
    (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85) (hσ : |σ| ≤ 1) :
    |(iteratedDeriv k (poleColumn j n) t + σ * iteratedDeriv k (poleDual j n) t) -
      ((bandSum false j n t k).re + σ * (bandSum true j n t k).re)| ≤ 5 / 10^23 := by
  refine ((combined_error j k hn hn' ht ht' hσ).trans
    (add_le_add (bandError_le false k) (bandError_le true k))).trans ?_
  interval_cases k <;> norm_num [rationalError]

/-- Outward-rounded error in units of 2⁻¹²⁸, for the fixed-point checker. -/
def bandRadius (dual : Bool) (k : ℕ) : ℕ :=
  1764023790119 * (if dual then 4 * 16^k else 3000 * 3^k)

theorem bandError_scaled (dual : Bool) (k : ℕ) :
    bandError dual k * 2^128 ≤ (bandRadius dual k : ℝ) := by
  refine (mul_le_mul_of_nonneg_right (bandError_le dual k) (by positivity : (0:ℝ) ≤ 2^128)).trans ?_
  cases dual <;> norm_num [bandRadius, rationalError]
  · linarith only [show (0:ℝ) ≤ 3^k by positivity]
  · linarith only [show (0:ℝ) ≤ 16^k by positivity]

theorem bandSum_scaled (dual : Bool) (j : Order) (k : ℕ) {n : ℤ} {t : ℝ}
    (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85) :
    ‖(bandWaves dual j n).moment k t - bandSum dual j n t k‖ * 2^128 ≤
      (bandRadius dual k : ℝ) :=
  (mul_le_mul_of_nonneg_right (bandSum_error dual j k hn hn' ht ht')
    (by positivity)).trans (bandError_scaled dual k)

theorem band_derivative_scaled (dual : Bool) (j : Order) (k : ℕ) {n : ℤ} {t : ℝ}
    (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85) :
    |iteratedDeriv k (if dual then poleDual j n else poleColumn j n) t -
      (bandSum dual j n t k).re| * 2^128 ≤ (bandRadius dual k : ℝ) :=
  (mul_le_mul_of_nonneg_right (band_derivative_error dual j k hn hn' ht ht')
    (by positivity)).trans (bandError_scaled dual k)

end TriangularVortexLattices.ExactCertificates.Quadrature

