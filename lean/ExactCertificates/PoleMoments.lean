import ExactCertificates.TrigExpansion

/-!
# Uniform moment bounds for the nonperiodic columns of §8

The absolute mass of each simple pole density is πu times the
coefficient norm. A double pole gives the integral of a triangle,
with mass (πu)²/2 times the coefficient norm. The second moments
use only the frequency support of that individual density.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open MeasureTheory Set
open scoped Real

namespace Pole

def densityMass (j : Order) (a : ℂ) (u : ℝ) : ℝ :=
  match j with
  | .simple => ‖a‖ * (π*u)
  | .double => ‖a‖ * (π*u)^2 / 2

theorem integral_density_norm (j : Order) (a : ℂ) {u : ℝ} (hu : 0 ≤ u) (n : ℝ) :
    (∫ y, ‖density j a u n y‖) = densityMass j a u := by
  simp only [density, norm_indicator_eq_indicator_norm]
  rw [integral_indicator measurableSet_Ioc]
  cases j with
  | simple =>
    simp only [amplitude, norm_mul, norm_phase, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I]
    rw [← intervalIntegral.integral_of_le hu, intervalIntegral.integral_const]
    unfold densityMass
    simp only [smul_eq_mul]
    ring
  | double =>
    have he : (∫ y in Ioc 0 u, ‖a * phase (u-y) n * amplitude .double u y‖) =
        ∫ y in Ioc 0 u, ‖a‖ * π^2 * (u-y) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      simp only [amplitude, norm_mul, norm_phase, one_mul, norm_neg, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        abs_of_nonneg (sub_nonneg.mpr hy.2), mul_assoc]
    rw [he, ← intervalIntegral.integral_of_le hu, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    unfold densityMass
    simp only [smul_eq_mul]
    ring

variable {ι : Type*} [Fintype ι]

theorem Expansion.moment_bound (E : Expansion ι) (j : Order) (n : ℝ) (k : ℕ) :
    (E.spectrum j n).spectrum.normalized.absMoment k ≤
      ∑ i, (π * E.u i)^k * densityMass j (E.a i) (E.u i) := by
  let f (i : ι) (y : ℝ) := (π*E.u i)^k * ‖density j (E.a i) (E.u i) n y‖
  have hi (i : ι) (_ : i ∈ Finset.univ) : Integrable (f i) :=
    (density_int _ _ _ _).norm.const_mul _
  have he (i : ι) : (∫ y, f i y) = (π*E.u i)^k * densityMass j (E.a i) (E.u i) := by
    unfold f
    rw [integral_const_mul, integral_density_norm _ _ (E.nonneg i)]
  simp_rw [← he]
  rw [← integral_finsetSum _ hi]
  refine integral_mono ((E.spectrum j n).spectrum.normalized.coeff_int k).norm
    (integrable_finsetSum _ hi) fun y => ?_
  change ‖Spectrum.rate (bandWidth (freq y)) ^ k *
    (∑ i, density j (E.a i) (E.u i) n y)‖ ≤ _
  rw [direct_rate, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold f
  by_cases hy : y ∈ Ioc 0 (E.u i)
  · have he : freq y = y := by
      rw [freq, min_eq_left (hy.2.trans (E.upper i)), max_eq_right hy.1.le]
    simp only [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hy.1.le, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by have := hy.1; positivity)
        (mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le) k) (norm_nonneg _)
  · simp [density, hy]

def poleBand (j : Order) (n : ℤ) := periodicExpansion.spectrum j n

theorem pole_moment (j : Order) (n : ℤ) (k : ℕ) :
    (poleBand j n).spectrum.normalized.absMoment k ≤
      match j with
      | .simple => weightedSum (k+1)
      | .double => weightedSum (k+2) / 2 := by
  apply (periodicExpansion.moment_bound j n k).trans
  cases j <;> simp only [weightedSum, Finset.sum_div]
  all_goals
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    simp only [densityMass, pow_add]
    ring

theorem pole_mass (j : Order) (n : ℤ) : (poleBand j n).spectrum.mass ≤ 120 := by
  rw [← Spectrum.normalized_mass]
  apply (pole_moment j n 0).trans
  obtain ⟨h₁,h₂,_⟩ := weighted_bounds
  cases j
  · exact h₁.le
  · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by linarith)

theorem pole_second (j : Order) (n : ℤ) :
    (poleBand j n).spectrum.normalized.absMoment 2 ≤ 320 := by
  apply (pole_moment j n 2).trans
  obtain ⟨_,_,h₃,h₄⟩ := weighted_bounds
  cases j
  · exact h₃.le
  · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by linarith)

def poleDual (j : Order) (n : ℤ) := (poleBand j n).spectrum.dual.normalized.profile

theorem pole_curvature (j : Order) (n : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    (|iteratedDeriv 2 (poleColumn j n) t| + |iteratedDeriv 2 (poleDual j n) t|) / 2 ≤ 40144 :=
  (poleBand j n).curvature_bound (pole_mass j n) (pole_second j n) ht

theorem pole_dual_decay (j : Order) (n : ℤ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv k (poleDual j n) t| ≤ 14^k * 408 * Real.exp (-(69/100)*t) := by
  apply ((poleBand j n).dual_derivative k ht).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [pole_mass j n]) (by positivity))
    (Real.exp_pos _).le

end Pole
end
end TriangularVortexLattices.ExactCertificates
