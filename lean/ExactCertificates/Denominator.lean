module

public import ExactCertificates.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

/-!
# Exact polynomial algebra for the interpolation profiles

Section 8.4 clears all value and derivative denominators in ℤ[X]. We
prove positivity in every degree and the resulting convex-combination
formula for a continuum of parameters z ≥ 0.
-/

@[expose] public section
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Polynomial

/-- The four profiles with a rational dependence on z. -/
inductive Profile where
  | plus | minus | upper | lower
  deriving DecidableEq

def extras : Profile → Finset ℤ
  | .plus  => {162, 163, 399, 1180, 1190}
  | .minus => {350, 736, 800, 3950}
  | .upper | .lower => ∅

theorem extras_pos (k : Profile) {m : ℤ} (hm : m ∈ extras k) : 0 < m := by
  cases k <;> simp [extras] at hm <;> omega

/-- Common denominator, including the calibration factors. -/
def denominator (k : Profile) : ℤ[X] :=
  (1 + X) ^ 3 * (∏ n ∈ finiteNodes, (Polynomial.C n + X) ^ 2) *
    (∏ m ∈ extras k, (Polynomial.C m + Polynomial.C 100 * X))

def degreeBound (k : Profile) : ℕ := 3 + 2 * finiteNodes.card + (extras k).card

theorem degreeBound_values :
    degreeBound .plus = 82 ∧ degreeBound .minus = 81 ∧
    degreeBound .upper = 77 ∧ degreeBound .lower = 77 := by
  simp only [degreeBound, finiteNodes_check.1]
  decide +kernel

private def positiveTo (p : ℤ[X]) (d : ℕ) : Prop :=
  p.natDegree ≤ d ∧ ∀ i, i ≤ d → 0 < p.coeff i

private theorem positiveTo_one : positiveTo 1 0 := by
  refine ⟨by simp, ?_⟩
  intro i hi
  have : i = 0 := by omega
  simp [this]

private theorem positiveTo_linear {p : ℤ[X]} {d : ℕ} (hp : positiveTo p d)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    positiveTo ((Polynomial.C a + Polynomial.C b * X) * p) (d + 1) := by
  have step (j : ℕ) : ((Polynomial.C a + Polynomial.C b * X) * p).coeff (j + 1) =
      a * p.coeff (j + 1) + b * p.coeff j := by
    rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul]
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    rintro (_ | i) hi
    · omega
    · rw [step, coeff_eq_zero_of_natDegree_lt (show p.natDegree < i + 1 by
        have := hp.1; omega), coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by
        have := hp.1; omega)]
      ring
  · rintro (_ | i) hi
    · rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul_zero,
          mul_zero, add_zero]
      exact mul_pos ha (hp.2 0 (Nat.zero_le _))
    · rw [step]
      have hnonneg : 0 ≤ p.coeff (i + 1) := by
        rcases le_or_gt (i + 1) d with h | h
        · exact (hp.2 _ h).le
        · rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt h)]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hnonneg)
        (mul_pos hb (hp.2 _ (by omega)))

private theorem positiveTo_pow {p : ℤ[X]} {d : ℕ} (hp : positiveTo p d)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    positiveTo ((Polynomial.C a + Polynomial.C b * X) ^ m * p) (d + m) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact positiveTo_linear ih ha hb

private theorem positiveTo_prod {p : ℤ[X]} {d : ℕ} (hp : positiveTo p d)
    {s : Finset ℤ} (hs : ∀ i ∈ s, 0 < i) {b : ℤ} (hb : 0 < b) (m : ℕ) :
    positiveTo ((∏ i ∈ s, (Polynomial.C i + Polynomial.C b * X) ^ m) * p)
      (d + m * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_assoc, Finset.card_insert_of_notMem ha,
      Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
    exact positiveTo_pow (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)))
      (hs a (Finset.mem_insert_self _ _)) hb m

private theorem denominator_positiveTo (k : Profile) :
    positiveTo (denominator k) (degreeBound k) := by
  have h₀ : positiveTo ((1 + X) ^ 3) 3 := by
    simpa using positiveTo_pow positiveTo_one (a := 1) (b := 1) (by decide) (by decide) 3
  have h₁ := positiveTo_prod h₀ (s := finiteNodes)
    (fun i hi => ((mem_finiteNodes i).mp hi).1.1) (b := 1) (by decide) 2
  have h₂ := positiveTo_prod h₁ (s := extras k) (fun _ hm => extras_pos k hm)
    (b := 100) (by decide) 1
  simpa [denominator, degreeBound, mul_comm, mul_left_comm, mul_assoc] using h₂

theorem denominator_coeff_pos (k : Profile) {i : ℕ} (hi : i ≤ degreeBound k) :
    0 < (denominator k).coeff i := (denominator_positiveTo k).2 _ hi

theorem denominator_degree (k : Profile) : (denominator k).natDegree = degreeBound k :=
  natDegree_eq_of_le_of_coeff_ne_zero (denominator_positiveTo k).1
    (denominator_coeff_pos k le_rfl).ne'

/-- The two exact divisions used for the value and first derivative rows at a node. -/
theorem node_divisions (k : Profile) {n : ℤ} (hn : n ∈ finiteNodes) :
    ∃ P Q : ℤ[X], denominator k * (1 + X) = P * (Polynomial.C n + X) ∧
      P = Q * (Polynomial.C n + X) := by
  have hd : (Polynomial.C n + X) ^ 2 ∣ denominator k := by
    unfold denominator
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun m : ℤ => (Polynomial.C m + X) ^ 2) hn) _) _
  obtain ⟨q, hq⟩ := hd
  refine ⟨q * (1 + X) * (Polynomial.C n + X), q * (1 + X), ?_, rfl⟩
  rw [hq]
  ring

theorem calibration_division (k : Profile) {m : ℤ} (hm : m ∈ extras k) :
    Polynomial.C m + Polynomial.C 100 * X ∣ denominator k :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
    (fun j : ℤ => Polynomial.C j + Polynomial.C 100 * X) hm) _

theorem cubic_divisions (k : Profile) {j : ℕ} (hj : j ≤ 3) :
    (1 + X) ^ j ∣ denominator k := by
  unfold denominator
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _) _

theorem denominator_eval (k : Profile) (z : ℝ) :
    aeval z (denominator k) =
      ∑ i ∈ Finset.range (degreeBound k + 1), ((denominator k).coeff i : ℝ) * z ^ i := by
  rw [aeval_eq_sum_range, denominator_degree]
  simp only [zsmul_eq_mul]

theorem denominator_pos (k : Profile) {z : ℝ} (hz : 0 ≤ z) :
    0 < aeval z (denominator k) := by
  rw [denominator_eval]
  apply Finset.sum_pos'
  · intro i hi
    have hc := denominator_coeff_pos k (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    positivity
  · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    rw [pow_zero, mul_one]
    exact_mod_cast denominator_coeff_pos k (Nat.zero_le _)

/-- The basis weights ωᵢ(z) from the common denominator. -/
def basisWeight (k : Profile) (z : ℝ) (i : ℕ) : ℝ :=
  ((denominator k).coeff i : ℝ) * z ^ i / aeval z (denominator k)

theorem basisWeight_nonneg (k : Profile) {z : ℝ} (hz : 0 ≤ z)
    {i : ℕ} (hi : i ≤ degreeBound k) : 0 ≤ basisWeight k z i := by
  unfold basisWeight
  have hw := denominator_coeff_pos k hi
  have hd := denominator_pos k hz
  positivity

theorem basisWeight_sum (k : Profile) {z : ℝ} (hz : 0 ≤ z) :
    ∑ i ∈ Finset.range (degreeBound k + 1), basisWeight k z i = 1 := by
  unfold basisWeight
  rw [← Finset.sum_div, ← denominator_eval, div_self (denominator_pos k hz).ne']

/-- A finite list of coefficientwise inequalities certifies a uniform
lower bound on the entire half-line z ≥ 0. -/
theorem basisWeight_lower (k : Profile) {z : ℝ} (hz : 0 ≤ z) (f : ℕ → ℝ)
    {c : ℝ} (hc : ∀ i ≤ degreeBound k, c ≤ f i) :
    c ≤ ∑ i ∈ Finset.range (degreeBound k + 1), basisWeight k z i * f i := by
  calc
    c = (∑ i ∈ Finset.range (degreeBound k + 1), basisWeight k z i) * c := by
      rw [basisWeight_sum k hz, one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left (hc i hi') (basisWeight_nonneg k hz hi')

/-- Recover a rational target from its coefficient row. -/
theorem basisWeight_reconstruct (k : Profile) {z : ℝ} (hz : 0 ≤ z)
    (P : ℤ[X]) (hp : P.natDegree ≤ degreeBound k) :
    ∑ i ∈ Finset.range (degreeBound k + 1),
      basisWeight k z i * ((P.coeff i : ℝ) / (denominator k).coeff i) =
      aeval z P / aeval z (denominator k) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hw : 0 < ((denominator k).coeff i : ℝ) := by
    exact_mod_cast denominator_coeff_pos k (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hd := denominator_pos k hz
  rw [basisWeight, zsmul_eq_mul]
  field_simp

end
end TriangularVortexLattices.ExactCertificates
