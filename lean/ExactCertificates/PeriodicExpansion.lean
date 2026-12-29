import ExactCertificates.Coupling

/-!
# Finite exponential sums for the core columns

Writing x = exp(2iθ), the cotangent factor is i(x+1)/(x−1) and
the squared cosecant is −4x/(x−1)². The simple quotient has 2k
unit terms. Removing the derivative in the double quotient leaves
1+3+⋯+(2k−1) = k² unit terms. The indexing below records those
multiplicities without any division by a possibly vanishing sine.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open scoped Real
namespace Pole

def κ : ℝ := π/36

theorem κ_pos : 0 < κ := by unfold κ; positivity

variable {ι : Type*} [Fintype ι]

def Expansion.cvalue (E : Expansion ι) (t : ℝ) :=
  ∑ i, E.a i * phase (E.u i) t

def Expansion.cslope (E : Expansion ι) (t : ℝ) :=
  ∑ i, E.a i * ((π:ℂ) * Complex.I * E.u i * phase (E.u i) t)

def Expansion.mass (E : Expansion ι) := ∑ i, ‖E.a i‖

theorem Expansion.value_eq (E : Expansion ι) (t : ℝ) : E.value t = (E.cvalue t).re := rfl

theorem Expansion.slope_eq (E : Expansion ι) (t : ℝ) :
    deriv E.value t = (E.cslope t).re := E.value_deriv t

abbrev SimpleIndex := Σ k : Fin 16, Fin k.val × Bool
abbrev DoubleIndex := Σ k : Fin 16, Σ j : Fin k.val, Option (Fin j.val × Bool)

def sFreq (p : SimpleIndex) : ℕ := if p.2.2 then p.2.1.val else p.2.1.val + 1

def dFreq (p : DoubleIndex) : ℕ :=
  match p.2.2 with
  | none => 0
  | some q => q.1.val+1

def shifted (k : Fin 16) (n : ℝ) := periodicExpansion.a k * phase (periodicExpansion.u k) n

def simpleExpansion (n : ℝ) : Expansion SimpleIndex where
  a p := shifted p.1 n * (κ * Complex.I) * phase (sFreq p / 18) (-n)
  u p := sFreq p / 18
  nonneg _ := by positivity
  upper p := by
    have h : sFreq p ≤ 15 := by unfold sFreq; split <;> omega
    have h' : (sFreq p : ℝ) ≤ 15 := by exact_mod_cast h
    linarith

def doubleExpansion (n : ℝ) : Expansion DoubleIndex where
  a p := shifted p.1 n * (-2 * (κ:ℂ)^2) * phase (dFreq p / 18) (-n)
  u p := dFreq p / 18
  nonneg _ := by positivity
  upper p := by
    have h : dFreq p ≤ 15 := by unfold dFreq; split <;> omega
    have h' : (dFreq p : ℝ) ≤ 15 := by exact_mod_cast h
    linarith

theorem simple_mass (n : ℝ) : (simpleExpansion n).mass = weightedSum 1 := by
  rw [Expansion.mass, Fintype.sum_sigma, weightedSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [simpleExpansion, shifted, norm_mul, norm_phase, mul_one, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos κ_pos, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  change _ = ‖periodicExpansion.a k‖ * (π * (k.val/18))^1
  unfold κ
  push_cast
  ring

private theorem odd_sum (k : ℕ) : (∑ j : Fin k, (2*j.val + 1)) = k^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

private theorem double_card (k : ℕ) :
    Fintype.card (Σ j : Fin k, Option (Fin j.val × Bool)) = k^2 := by
  simp only [Fintype.card_sigma, Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, mul_comm _ 2, odd_sum]

theorem double_mass (n : ℝ) : (doubleExpansion n).mass = weightedSum 2 / 2 := by
  rw [Expansion.mass, Fintype.sum_sigma, weightedSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [doubleExpansion, shifted, norm_mul, norm_phase, mul_one, norm_neg, norm_pow,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos κ_pos, Finset.sum_const,
    Finset.card_univ, double_card, nsmul_eq_mul]
  change _ = ‖periodicExpansion.a k‖ * (π * (k.val/18))^2 / 2
  unfold κ
  push_cast
  ring

def simplePoly (k : ℕ) (x : ℂ) := ∑ j : Fin k, (x^j.val + x^(j.val+1))

def doublePoly (k : ℕ) (x : ℂ) :=
  ∑ j : Fin k, (1 + ∑ l : Fin j.val, (x^(l.val+1) + x^(l.val+1)))

private theorem shifted_geom (k : ℕ) (x : ℂ) :
    (∑ j : Fin k, (x^(j.val+1) + x^(j.val+1))) * (x-1) = 2*x*(x^k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, add_mul]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

theorem simplePoly_clear (k : ℕ) (x : ℂ) :
    simplePoly k x * (x-1) = (x+1)*(x^k-1) := by
  unfold simplePoly
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, add_mul]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

theorem doublePoly_clear (k : ℕ) (x : ℂ) :
    doublePoly k x * (x-1)^2 = 2*x*(x^k-1) - k*(x^2-1) := by
  unfold doublePoly
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, add_mul]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    rw [Nat.cast_succ]
    linear_combination (x-1) * shifted_geom k x

private theorem phase_translate (m : ℕ) (n t : ℝ) :
    phase (m/18) (-n) * phase (m/18) t = z (t-n)^m := by
  rw [← phase_nat, phase, phase, phase, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem simple_cvalue (n t : ℝ) :
    (simpleExpansion n).cvalue t =
      ∑ k, shifted k n * (κ * Complex.I) * simplePoly k.val (z (t-n)) := by
  rw [Expansion.cvalue, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, simplePoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [simpleExpansion, mul_assoc, phase_translate, sFreq, ite_true, Bool.false_eq_true,
    ite_false, mul_add]

set_option maxHeartbeats 1000000 in
theorem double_cvalue (n t : ℝ) :
    (doubleExpansion n).cvalue t =
      ∑ k, shifted k n * (-2 * (κ:ℂ)^2) * doublePoly k.val (z (t-n)) := by
  rw [Expansion.cvalue, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma, doublePoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_option, Fintype.sum_prod_type, mul_add, mul_one, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [doubleExpansion, mul_assoc, phase_translate, dFreq, pow_zero, mul_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_bool]
  simp only [doubleExpansion, mul_assoc, phase_translate, dFreq, mul_add]

end Pole
end
end TriangularVortexLattices.ExactCertificates
