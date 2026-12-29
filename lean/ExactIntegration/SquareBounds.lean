import ExactFourier.Basis
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bounds for the square comparison

After multiplying the first Gaussian moment by exp(t), with t = πσ ≥ π,
the two leading square shells dominate the first triangular shell by more
than 0.076. A geometric majorant for the remaining triangular shells costs
at most 0.057 / 0.9. All decimals in these bounds are exact rationals.
-/

noncomputable section
open SQ Set Real
namespace Vortex.SquareBounds

def d : ℝ := 1 / triBeta

theorem d_pos : 0 < d := div_pos one_pos triBeta_pos

theorem d_bounds : 1.1547 < d ∧ d < 1.15471 := by
  have h : d ^ 2 = 4/3 := by rw [d,div_pow,triBeta_sq]; norm_num
  constructor <;> nlinarith [d_pos]

private theorem first_exp : 1.625 < exp ((d-1) * π) := by
  have h : 0.4859 < (d-1) * π := by
    nlinarith [d_bounds.1, pi_gt_d4]
  refine lt_trans ?_ (exp_lt_exp.mpr h)
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.4859) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem square_exp : 0.0425 < exp (-π) := by
  have h : exp π < 23.5 := by
    calc
      _ < exp ((3 : ℕ) + 0.1416) := exp_lt_exp.mpr (by push_cast; linarith [pi_lt_d4])
      _ = exp 1 ^ 3 * exp 0.1416 := by rw [exp_add, exp_one_pow]
      _ ≤ 2.718282 ^ 3 * (1 / (1 - 0.1416)) := by
        exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _)
          (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) (exp_pos _).le
          (by norm_num)
      _ < _ := by norm_num
  rw [exp_neg, ← one_div, lt_div_iff₀ (exp_pos _)]
  linarith

private theorem third_exp {t : ℝ} (ht : π ≤ t) : 2200 < exp ((d*3-1)*t) := by
  have h : (7 : ℕ) + (0.74 : ℝ) < (d*3-1)*t := by
    push_cast
    nlinarith [d_bounds.1, pi_gt_d4]
  refine lt_trans ?_ (exp_lt_exp.mpr h)
  rw [exp_add, ← exp_one_pow]
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.74) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  rw [show (37:ℝ)/50 = 0.74 by norm_num] at he
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71828) (by linarith [exp_one_gt_d9] : (2.71828 : ℝ) ≤ exp 1) 7)
    he (by norm_num) (by positivity))

private theorem growth_exp {t : ℝ} (ht : π ≤ t) : 25 < exp (d*t) := by
  have h : (3 : ℕ) + (0.5 : ℝ) < d*t := by push_cast; nlinarith [pi_gt_d4,d_bounds.1]
  refine lt_trans ?_ (exp_lt_exp.mpr h)
  rw [exp_add, ← exp_one_pow]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 3)
    (Real.add_one_le_exp 0.5) (by norm_num) (by positivity))

private theorem growth_exp' {t : ℝ} (ht : π ≤ t) : 8 < exp ((2-d)*t) := by
  have h : (2 : ℕ) + (0.5 : ℝ) < (2-d)*t := by
    push_cast
    nlinarith [pi_gt_d4,d_bounds.2]
  refine lt_trans ?_ (exp_lt_exp.mpr h)
  rw [exp_add, ← exp_one_pow]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith [exp_one_gt_d9] : (2.7 : ℝ) ≤ exp 1) 2)
    (Real.add_one_le_exp 0.5) (by norm_num) (by positivity))

def head (t : ℝ) := 4 + 8 * exp (-t) - 6 * d * exp (-((d-1)*t))

private theorem head_deriv (t : ℝ) :
    HasDerivAt head ((6*d*(d-1) * exp ((2-d)*t) - 8) * exp (-t)) t := by
  have hd := (((hasDerivAt_id' t).neg.exp.const_mul 8).const_add 4).fun_sub
    ((((hasDerivAt_id' t).const_mul (d-1)).neg.exp).const_mul (6*d))
  refine hd.congr_deriv ?_
  simp only [Pi.neg_apply]
  rw [sub_mul _ 8, mul_assoc (6*d*(d-1)), ← exp_add, show (2-d)*t + -t = -((d-1)*t) by ring]
  ring

theorem head_bound {t : ℝ} (ht : π ≤ t) : 0.076 < head t := by
  have hm : MonotoneOn head (Ici π) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y _ => (head_deriv y).continuousAt.continuousWithinAt)
      (fun y _ => (head_deriv y).hasDerivWithinAt) ?_
    intro y hy
    have h : π ≤ y := interior_subset hy
    have hp : 1 ≤ 6*d*(d-1) := by nlinarith [d_bounds.1]
    exact mul_nonneg (sub_nonneg.mpr (le_trans (growth_exp' h).le
      (le_mul_of_one_le_left (exp_pos _).le hp))) (exp_pos _).le
  refine lt_of_lt_of_le ?_ (hm (mem_Ici.mpr le_rfl) ht ht)
  have hx : 6 * d * exp (-((d-1)*π)) < 6 * 1.15471 / 1.625 := by
    rw [exp_neg, ← div_eq_mul_inv]
    exact div_lt_div₀ (by linarith [d_bounds.2]) first_exp.le (by norm_num) (by positivity)
  unfold head
  linarith [square_exp]

/-- The normalized first-moment summand. -/
def term (t x : ℝ) := x * exp (-((x-1)*t))

theorem term_nonneg (t : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ term t x :=
  mul_nonneg hx (exp_pos _).le

private theorem tail_step {t x : ℝ} (ht : π ≤ t) (hx : 3 ≤ x) :
    4 * (x+1)^2 * term t (d*(x+1)) ≤ (4 * x^2 * term t (d*x)) * 0.1 := by
  have hp := d_pos
  have hxe : 0 ≤ x := by linarith
  have hpow : (x+1)^3 ≤ 2.5*x^3 := by
    calc
      _ ≤ (4/3*x)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hineq : (x+1)^3 * exp (-(d*t)) ≤ x^3 * 0.1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    refine hpow.trans ?_
    linarith [mul_le_mul_of_nonneg_left (growth_exp ht).le (show 0 ≤ x^3 by positivity)]
  unfold term
  rw [show -((d*(x+1)-1)*t) = -((d*x-1)*t) + -(d*t) by ring, exp_add]
  convert mul_le_mul_of_nonneg_left hineq (show 0 ≤ 4*d*exp (-((d*x-1)*t)) by positivity)
    using 1 <;> ring

theorem tail_bound {t : ℝ} (ht : π ≤ t) {n : ℕ} (hn : 3 ≤ n) :
    4 * (n:ℝ)^2 * term t (d*n) ≤ 0.057 * 0.1^(n-3) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_ofNat,Nat.sub_self,pow_zero,mul_one,term]
    rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith [d_bounds.2, third_exp ht]
  | succ n hn ih =>
    rw [Nat.cast_succ, show n + 1 - 3 = n - 3 + 1 by omega, pow_succ (0.1 : ℝ), ← mul_assoc 0.057]
    exact (tail_step ht (by exact_mod_cast hn : 3 ≤ (n : ℝ))).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))

def majorant (t : ℝ) (n : ℕ) :=
  if n = 1 then 6 * term t d else if 3 ≤ n then 0.057 * 0.1^(n-3) else 0

theorem majorant_nonneg (t : ℝ) (n : ℕ) : 0 ≤ majorant t n := by
  have hp := d_pos
  unfold majorant term
  split_ifs <;> positivity

theorem majorant_sum (t : ℝ) :
    HasSum (majorant t) (6 * term t d + 0.057 / 0.9) := by
  have hg : HasSum (fun n => majorant t (n+3)) (0.057 / 0.9) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.1)
      (by norm_num)).mul_left 0.057
    convert h using 1
    · ext n
      simp [majorant, show n + 3 ≠ 1 by omega]
    · norm_num
  have hs := (summable_nat_add_iff 3).mp hg.summable
  refine hs.hasSum_iff.mpr ?_
  rw [← hs.sum_add_tsum_nat_add 3, hg.tsum_eq]
  norm_num [Finset.sum_range_succ,majorant]

end Vortex.SquareBounds
