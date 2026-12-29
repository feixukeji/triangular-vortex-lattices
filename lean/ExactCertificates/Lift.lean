module

public import ExactCertificates.JetBounds
public import ExactCertificates.Stability
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Removing extra interpolation nodes in §6

Bound the norm of the prescribed extra-node data and propagate a uniform
bound on the curvature of a normalized correction via Taylor's theorem.
Only the final implication requires the existence of such a correction.
-/

@[expose] public section
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real Set
open scoped Classical

def extraValue (n : ℤ) :=
  if n ∈ nodes ∧ n ∉ shells then epsilon * exp (-(n:ℝ)) else 0

def extraJet (k : ℕ) := jetNorm k (extraValue k) 0

theorem extraValue_small {n : ℤ} (hn : n ≤ 39) : extraValue n = 0 := by
  simp [extraValue, nodes_le_39_iff_shells n hn]

theorem extraJet_small {k : ℕ} (hk : k < 40) : extraJet k = 0 := by
  simp [extraJet, extraValue_small (n := k) (by omega), jetNorm, nodeJet]

theorem extraJet_le (k : ℕ) : extraJet (k+40) ≤ 28*epsilon*exp (-(k+40:ℝ)) := by
  let n : ℤ := (k:ℤ)+40
  have hn : 40 ≤ n := by unfold n; omega
  have he : (k:ℝ)+40 = n := by unfold n; push_cast; rfl
  have hp : 0 < epsilon := by norm_num [epsilon]
  rw [he, extraJet, Int.natCast_add]
  change jetNorm n (extraValue n) 0 ≤ _
  unfold extraValue
  split
  next h =>
    have hh : n ∉ coreNodes := by simp [coreNodes]; omega
    have hr : jetRate n = 0 := by simp [jetRate, hh]
    have hd : |jetShift n| ≤ 3 := by
      rw [jetShift, hr, zero_sub, abs_neg]
      exact (periodicProduct_jets h.1.2).2.2.2.2.le
    have hq := nodeQ_lower h.1.2
    have hq' : 0 < nodeQ (n%36) := by linarith
    have hi : (nodeQ (n%36))⁻¹ ≤ 7 := by
      rw [← one_div, div_le_iff₀ hq']
      linarith
    simp only [jetNorm, nodeJet, hr, zero_mul, exp_zero, one_div, zero_add, abs_mul,
      abs_of_pos hp, abs_of_pos (exp_pos _), abs_of_pos (inv_pos.mpr hq')]
    have hi' := mul_le_mul hi hd (abs_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ epsilon * exp (-(n:ℝ)) by positivity),
      mul_le_mul_of_nonneg_right hi' (show 0 ≤ epsilon * exp (-(n:ℝ)) by positivity)]
  next => simp only [jetNorm, nodeJet, mul_zero, add_zero, abs_zero]; positivity

theorem extraJet_sum : Summable extraJet ∧ (∑' n : ℕ, extraJet n) ≤ jetMass := by
  have hr : Summable (fun k : ℕ => 28*epsilon*exp (-(k+40:ℝ))) := by
    have h : ∀ n : ℕ, -((n : ℝ) + 40) = -40 + (n : ℝ) * (-1) := by intro n; ring
    simp_rw [h, exp_add, exp_nat_mul, ← mul_assoc]
    exact (summable_geometric_of_lt_one (exp_pos _).le
      (exp_neg_one_lt_half.trans (by norm_num))).mul_left _
  have hs : Summable (fun k : ℕ => extraJet (k+40)) :=
    hr.of_nonneg_of_le (fun _ => jetNorm_nonneg _ _ _) extraJet_le
  have h := (summable_nat_add_iff 40).mp hs
  refine ⟨h, ?_⟩
  rw [← h.sum_add_tsum_nat_add 40, Finset.sum_eq_zero (fun k hk =>
    extraJet_small (Finset.mem_range.mp hk)), zero_add, ← jetMass_series]
  exact hs.tsum_le_tsum extraJet_le hr

/-- A uniform half-curvature bound controls the error at a stationary point. -/
theorem stationary_taylor {F : ℝ → ℝ} {n t M : ℝ} (hs : ContDiff ℝ 2 F)
    (hd : deriv F n = 0)
    (hc : ∀ x : ℝ, 0 ≤ x → |iteratedDeriv 2 F x| ≤ 2*M) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    |F t - F n| ≤ M * (t-n)^2 := by
  rcases eq_or_ne n t with rfl | h
  · simp
  obtain ⟨u, hu, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h hs.contDiffOn
  have h₁ : ContDiffAt ℝ (1:ℕ) F n :=
    (hs.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffAt
  have h₂ := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) h₁ left_mem_uIcc
  rw [taylorWithinEval_succ, taylor_within_zero_eval, h₂, iteratedDeriv_one, hd,
    smul_zero, add_zero] at he
  have hu' : 0 ≤ u := (le_min hn ht).trans hu.1.le
  norm_num [Nat.factorial] at he
  rw [he, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (t-n)), abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_right (hc u hu') (sq_nonneg (t-n))]

/-- The normalized correction raises all extra-node values and preserves all true
shell zeros. The hypotheses isolate the interpolation estimate used in §6.1. -/
theorem lift_to_shells {S F : ℝ → ℝ}
    (hS : ∀ t : ℝ, 0 ≤ t → epsilon₀ * integerDist nodes t ^ 2 ≤ S t)
    (hz : ∀ n ∈ nodes, S n = 0)
    (hs : ContDiff ℝ 2 F)
    (hj : ∀ n ∈ nodes, F n = extraValue n ∧ deriv F n = 0)
    (hc : ∀ t : ℝ, 0 ≤ t → |iteratedDeriv 2 F t| ≤
      2 * (2 * (∑' n : ℕ, extraJet n) * 1380000 * 40145)) :
    (∀ n ∈ shells, S n + F n = 0) ∧
    (∀ t : ℝ, 0 ≤ t → stableMargin * stabilityWeight t ≤
      exp (-π * (17/50) * t) * (S t + F t)) := by
  constructor
  · intro n hn
    have h := shells_subset_nodes hn
    rw [hz _ h, (hj _ h).1]
    simp [extraValue, hn]
  intro t ht
  obtain ⟨n, hn, he, hm⟩ := stability_comparison ht
  obtain ⟨hv,hd⟩ := hj n hn
  have h₁ := hS t ht
  rw [he, sq_abs] at h₁
  have h₂ : ∀ u : ℝ, 0 ≤ u → |iteratedDeriv 2 F u| ≤ 2 * correctionLoss := by
    intro u hu
    unfold correctionLoss
    linarith only [hc u hu, extraJet_sum.2]
  have h₃ := (abs_le.mp (stationary_taylor hs hd h₂ (by exact_mod_cast hn.1.le) ht)).1
  rw [hv] at h₃
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  unfold correctedLowerBound
  by_cases h : n ∈ shells
  · simp only [extraValue, hn, h, not_true_eq_false, and_false, ite_false, ite_true] at h₃ ⊢
    linarith only [h₁, h₃]
  · simp only [extraValue, hn, h, not_false_eq_true, and_self, ite_false, ite_true] at h₃ ⊢
    linarith only [h₁, h₃]

end
end TriangularVortexLattices.ExactCertificates
