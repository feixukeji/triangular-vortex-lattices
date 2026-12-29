import ExactCertificates.TrigFactor

/-!
# Exact trigonometric coefficients of P

After factoring off z⁻¹⁵, collecting the positive and negative powers
uses only w² = w − 1 and conjugate w = 1 − w. The coefficients below
are twice the positive Fourier coefficients. The unpaired constant is 12.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open scoped Real ComplexConjugate
namespace Pole

def coeffA (k : Fin 16) : ℤ :=
  [12, -4, 4, -4, -16, -4, -8, -10, 4, -2, 4, 8, 0, 2, 0, -2][k.val]?.getD 0

def coeffB (k : Fin 16) : ℤ :=
  [0, 14, 4, 16, 12, -2, 8, -4, -8, -2, -8, -4, 4, -2, 4, 0][k.val]?.getD 0

def periodicExpansion : Expansion (Fin 16) where
  a k := coeffA k + coeffB k * w
  u k := k.val / 18
  nonneg k := by positivity
  upper k := by
    have h : (k.val : ℝ) ≤ 15 := by exact_mod_cast (show k.val ≤ 15 by omega)
    linarith

private def polyA (x : ℂ) : ℂ := -1 + x + x^3 + x^4 - x^8 - x^10 - x^11 + x^15

private def polyB (x : ℂ) : ℂ := -x - x^3 + x^5 + x^7 + x^8 + x^10 - x^12 - x^14

set_option maxHeartbeats 1000000 in
private theorem monic_linear (x : ℂ) : monic x = polyA x + polyB x*w := by
  unfold monic polyA polyB
  linear_combination ((1 - x - x^3 - x^4 + x^10 + x^12) +
    (1 + x^2 - x^4 - x^7 + x^8 - x^9)*w +
    (-1 + x - x^2 + x^3)*w^2) * w_sq

private def cleared (x : ℂ) (k : Fin 16) :=
  ((coeffA k:ℂ) + coeffB k * w) * x^(15+k.val) +
    ((coeffA k:ℂ) + coeffB k * (1-w)) * x^(15-k.val)

set_option maxHeartbeats 1600000 in
private theorem coefficient_identity (x : ℂ) :
    (∑ k, cleared x k) = -2 * monic x ^ 2 := by
  rw [monic_linear]
  norm_num [Fin.sum_univ_succ, cleared, coeffA, coeffB]
  unfold polyA polyB
  linear_combination 2 * (-x - x^3 + x^5 + x^7 + x^8 + x^10 - x^12 - x^14)^2 * w_sq

private theorem z_conj_pow (t : ℝ) (k : Fin 16) :
    conj (z t ^ k.val) * z t ^ 15 = z t ^ (15-k.val) := by
  have h : k.val + (15-k.val) = 15 := by omega
  calc
    _ = conj (z t ^ k.val) * (z t ^ k.val * z t ^ (15-k.val)) := by rw [← pow_add, h]
    _ = _ := by rw [map_pow, ← mul_assoc, ← mul_pow, z_conj_mul, one_pow, one_mul]

private theorem cleared_value (t : ℝ) (k : Fin 16) :
    (2:ℂ) * ((periodicExpansion.a k * phase (periodicExpansion.u k) t).re:ℂ) * z t ^15 =
      cleared (z t) k := by
  have he (v : ℂ) : 2*(v.re:ℂ) = v + conj v := by rw [Complex.add_conj]; push_cast; rfl
  change (2:ℂ) * ((((coeffA k:ℂ) + coeffB k * w) * phase (k.val/18) t).re:ℂ) * z t ^15 = _
  rw [he, phase_nat, add_mul, map_mul, map_add, map_mul, w_conj,
    map_intCast, map_intCast, mul_assoc _ (conj _), z_conj_pow]
  unfold cleared
  rw [pow_add]
  ring

theorem periodicExpansion_value : periodicExpansion.value = periodicProduct := by
  funext t
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (pow_ne_zero 15 (z_nonzero t))
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [product_monic, Expansion.value, Complex.re_sum, Complex.ofReal_sum,
    ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp_rw [cleared_value]
  rw [coefficient_identity]
  ring


/-- Both pole functions have smooth representatives without excluding n. -/
def poleColumn (j : Order) (n : ℤ) := periodicExpansion.column j n

theorem poleColumn_smooth (j : Order) (n : ℤ) (k : ℕ) :
    ContDiff ℝ k (poleColumn j n) := periodicExpansion.column_smooth j n k

theorem pole_simple {n : ℤ} (hn : n % 36 ∈ residues) (t : ℝ) :
    poleColumn .simple n t * (t-n) = periodicProduct t := by
  have h := periodicExpansion.column_simple n t
  rw [periodicExpansion_value, (periodicProduct_jets hn).1, sub_zero] at h
  exact h

theorem pole_double {n : ℤ} (hn : n % 36 ∈ residues) (t : ℝ) :
    poleColumn .double n t * (t-n)^2 = periodicProduct t := by
  have h := periodicExpansion.column_double n t
  rw [periodicExpansion_value, (periodicProduct_jets hn).1, (periodicProduct_jets hn).2.1,
    sub_zero, zero_mul, sub_zero] at h
  exact h

private def upper (k : Fin 16) : ℤ :=
  [12000, 12490, 6929, 14423, 14423, 5292, 8000, 12490, 6929, 3465, 6929, 6929, 4000, 2000, 4000, 2000][k.val]?.getD 0

private theorem coeff_table :
    ∀ k : Fin 16, 0 ≤ upper k ∧
      1000^2 * (coeffA k ^ 2 + coeffA k * coeffB k + coeffB k ^ 2) ≤ upper k ^ 2 := by
  decide +kernel

private theorem coeff_norm (k : Fin 16) :
    ‖periodicExpansion.a k‖^2 = (coeffA k:ℝ)^2 + (coeffA k:ℝ) * coeffB k + (coeffB k:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change ((coeffA k:ℂ) + coeffB k * w) * conj ((coeffA k:ℂ) + coeffB k * w) = _
  rw [map_add, map_mul, map_intCast, map_intCast, w_conj]
  push_cast
  linear_combination -((coeffB k:ℂ)^2) * w_sq

private theorem norm_bound (k : Fin 16) : ‖periodicExpansion.a k‖ ≤ (upper k : ℝ) / 1000 := by
  obtain ⟨hp,hu⟩ := coeff_table k
  have h₀ : 0 ≤ (upper k : ℝ) := by exact_mod_cast hp
  have he := Int.cast_le (R := ℝ) |>.mpr hu
  push_cast at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [coeff_norm]
  linarith only [he]

def weightedSum (n : ℕ) :=
  ∑ k, ‖periodicExpansion.a k‖ * (π * periodicExpansion.u k)^n

private def weightedInt (n : ℕ) : ℤ :=
  ∑ k, upper k * (31416*(k.val : ℤ))^n

private theorem weighted_table :
    weightedInt 1 < 120*1000*180000^1 ∧ weightedInt 2 < 240*1000*180000^2 ∧
    weightedInt 3 < 320*1000*180000^3 ∧ weightedInt 4 < 640*1000*180000^4 := by
  decide +kernel

private theorem weighted_transfer (n : ℕ) (M : ℤ)
    (h : weightedInt n < M * 1000 * 180000^n) : weightedSum n < M := by
  have he := Int.cast_lt (R := ℝ) |>.mpr h
  unfold weightedInt at he
  push_cast at he
  apply lt_of_le_of_lt _ ((div_lt_iff₀ (by positivity : (0:ℝ) < 1000*180000^n)).mpr
    (by rwa [← mul_assoc]))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun k _ => ?_
  have hp : 0 ≤ (upper k:ℝ) := by exact_mod_cast (coeff_table k).1
  have hu : π * periodicExpansion.u k ≤ (31416*(k.val:ℝ))/180000 := by
    change π * ((k.val:ℝ)/18) ≤ _
    have hk : 0 ≤ (k.val:ℝ) := by positivity
    linarith only [mul_le_mul_of_nonneg_right Real.pi_lt_d4.le hk]
  have hb := mul_le_mul (norm_bound k)
    (pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le (periodicExpansion.nonneg k)) hu n)
    (pow_nonneg (mul_nonneg Real.pi_pos.le (periodicExpansion.nonneg k)) _) (by positivity)
  rw [div_pow, div_mul_div_comm] at hb
  exact hb

theorem weighted_bounds :
    weightedSum 1 < 120 ∧ weightedSum 2 < 240 ∧ weightedSum 3 < 320 ∧ weightedSum 4 < 640 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := weighted_table
  exact ⟨by simpa using weighted_transfer _ _ h₁, by simpa using weighted_transfer _ _ h₂,
    by simpa using weighted_transfer _ _ h₃, by simpa using weighted_transfer _ _ h₄⟩

end Pole

end
end TriangularVortexLattices.ExactCertificates
