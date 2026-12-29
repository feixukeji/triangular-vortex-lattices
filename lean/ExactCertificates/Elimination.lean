import ExactCertificates.Cone
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith

/-!
# Removing the continuous parameter in the sign tests

The numerator after clearing the last pole has two boundary coefficients
and one coefficient for each adjacent pair of weights. This proof keeps
the constant term at t = 0 and needs only positivity of z there.
-/
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
namespace Elimination
open Polynomial

def weight (k : Profile) (i : ℕ) := ((denominator k).coeff i : ℝ)

theorem weight_pos (k : Profile) {i : ℕ} (hi : i ≤ degreeBound k) :
    0 < weight k i := by unfold weight; exact_mod_cast denominator_coeff_pos k hi

def average (k : Profile) (z : ℝ) (p : ℕ → ℝ) :=
  ∑ i ∈ Finset.range (degreeBound k+1), basisWeight k z i * p i

def interiorTest (k : Profile) (t r : ℝ) (p : ℕ → ℝ) (i : ℕ) :=
  (weight k (i+1)*t*p (i+1) + weight k i * p i) /
    (weight k (i+1) + weight k i) + r

theorem combine {a b : ℕ → ℝ} {d : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (h₀ : 0 ≤ a 0) (hend : 0 ≤ b d) (h : ∀ i < d, 0 ≤ a (i+1) + b i) :
    0 ≤ ∑ i ∈ Finset.range (d+1), (a i * z^i + b i * z^(i+1)) := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun i => a i * z^i),
    Finset.sum_range_succ (fun i => b i * z^(i+1)), pow_zero, mul_one]
  have hs : 0 ≤ ∑ i ∈ Finset.range d, (a (i+1) + b i) * z^(i+1) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (h _ (Finset.mem_range.mp hi)) (pow_nonneg hz _)
  simp only [add_mul, Finset.sum_add_distrib] at hs
  linarith only [hs,h₀,mul_nonneg hend (pow_nonneg hz (d+1))]

/-- The test list in (test) implies a sign on the full half-line in z. -/
theorem sign (k : Profile) (p : ℕ → ℝ) {t z r : ℝ} (ht : 0 ≤ t) (hz : 0 < z)
    (h₀ : 0 ≤ t*p 0 + r)
    (h : ∀ i < degreeBound k, 0 ≤ interiorTest k t r p i)
    (hd : 0 ≤ p (degreeBound k) + r) :
    0 ≤ average k z p + (1+z)/(t+z)*r := by
  let a := fun i => weight k i * (t*p i+r)
  let b := fun i => weight k i * (p i+r)
  have ha : 0 ≤ a 0 := mul_nonneg (weight_pos k (Nat.zero_le _)).le h₀
  have hb : 0 ≤ b (degreeBound k) := mul_nonneg (weight_pos k le_rfl).le hd
  have hi (i : ℕ) (hi : i < degreeBound k) : 0 ≤ a (i+1) + b i := by
    have hw := add_pos (weight_pos k (show i+1 ≤ degreeBound k from hi)) (weight_pos k hi.le)
    have hh := h i hi
    rw [interiorTest, ← neg_le_iff_add_nonneg, le_div_iff₀ hw] at hh
    dsimp [a,b]
    linarith only [hh]
  have hn := combine hz.le ha hb hi
  have hD := denominator_pos k hz.le
  have hp := add_pos_of_nonneg_of_pos ht hz
  apply nonneg_of_mul_nonneg_left _ (mul_pos hp hD)
  refine hn.trans_eq ?_
  rw [average]
  have he : (1+z)/(t+z)*r =
      (∑ i ∈ Finset.range (degreeBound k+1), basisWeight k z i * ((1+z)/(t+z)*r)) := by
    rw [← Finset.sum_mul,basisWeight_sum k hz.le,one_mul]
  conv_rhs => enter [1,2]; rw [he]
  rw [← Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold a b weight basisWeight
  rw [pow_succ]
  field_simp
  ring

/-- Deleting the constant and linear coefficients when a polynomial
and its first derivative vanish at the expansion center. -/
theorem double_zero {P : ℝ[X]} {n : ℝ}
    (h₀ : P.eval n = 0) (h₁ : (derivative P).eval n = 0) :
    (X - Polynomial.C n)^2 ∣ P := by
  obtain ⟨Q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot P n from h₀)
  have hz : IsRoot Q n := by
    simpa [hq,derivative_mul] using h₁
  obtain ⟨R,hr⟩ := dvd_iff_isRoot.mpr hz
  exact ⟨R,by rw [hq,hr]; ring⟩

end Elimination
end
end TriangularVortexLattices.ExactCertificates
