module

public import ExactCertificates.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-!
# Removing the extra nodes

We prove the real-variable estimates of §6.1. The last theorem compares
the explicit post-interpolation quadratic lower bound with the stability
weight. It does not construct the radial interpolation operator.
-/

@[expose] public section

namespace TriangularVortexLattices.ExactCertificates

noncomputable section
open scoped Classical Pointwise

/-- Distance to an integer set in the radial variable. -/
def integerDist (X : Set ℤ) (t : ℝ) : ℝ :=
  Metric.infDist t ((Int.cast : ℤ → ℝ) '' X)

theorem integerDist_nonneg (X : Set ℤ) (t : ℝ) : 0 ≤ integerDist X t :=
  Metric.infDist_nonneg

theorem integerDist_le {X : Set ℤ} {n : ℤ} (hn : n ∈ X) (t : ℝ) :
    integerDist X t ≤ |t - n| := by
  rw [← Real.dist_eq]
  exact Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hn)

theorem integerDist_attained {X : Set ℤ} (hne : X.Nonempty) (t : ℝ) :
    ∃ n ∈ X, integerDist X t = |t - n| := by
  have hc : IsClosed ((Int.cast : ℤ → ℝ) '' X) :=
    Real.isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete _)
  obtain ⟨_, ⟨n, hn, rfl⟩, he⟩ := hc.exists_infDist_eq_dist (hne.image _) t
  exact ⟨n, hn, by rw [← Real.dist_eq]; exact he⟩

theorem shell_distance_sq_le {t : ℝ} (ht : 0 ≤ t) :
    integerDist shells t ^ 2 ≤ 9 * (1 + t) := by
  let m := ⌊Real.sqrt t⌋₊
  have hm : (m : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg t)
  have hm' : Real.sqrt t < (m : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt t)
  have h₀ : 0 ≤ (m : ℝ) := by positivity
  have h₁ : (m : ℝ) ^ 2 ≤ t := by
    simpa [Real.sq_sqrt ht] using (pow_le_pow_left₀ h₀ hm 2)
  have h₂ : t ≤ ((m : ℝ) + 1) ^ 2 := by
    simpa [Real.sq_sqrt ht] using (pow_le_pow_left₀ (Real.sqrt_nonneg t) hm'.le 2)
  have hd := integerDist_le (square_mem_shells (m := (m : ℤ) + 1) (by omega)) t
  push_cast at hd
  rw [abs_of_nonpos (sub_nonpos.mpr h₂)] at hd
  have hd' : integerDist shells t ≤ 2 * m + 1 := by linarith
  exact (pow_le_pow_left₀ (integerDist_nonneg _ _) hd' 2).trans
    (by nlinarith [sq_nonneg ((m : ℝ) - 1)])

theorem one_mem_nodes : (1 : ℤ) ∈ nodes := ⟨by decide, by decide⟩

/-- The gap between positive interpolation nodes is uniformly bounded. -/
theorem node_distance_le_three {t : ℝ} (ht : 0 ≤ t) : integerDist nodes t ≤ 3 := by
  by_cases ht' : t < 3
  · refine (integerDist_le one_mem_nodes t).trans ?_
    rw [Int.cast_one, abs_le]
    constructor <;> linarith
  let m : ℤ := ⌊t⌋
  have hm : (m : ℝ) ≤ t := Int.floor_le _
  have hm' : t < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hm₀ : (3 : ℤ) ≤ m := Int.le_floor.mpr (by push_cast; linarith)
  let a : Fin 36 := ⟨(m % 36).toNat, by omega⟩
  have ha : (a.val : ℤ) = m % 36 := Int.toNat_of_nonneg (by omega)
  have tab : ∀ i : Fin 36, ∃ k : Fin 6,
      ((i.val : ℤ) + (k.val - 2 : ℤ)) % 36 ∈ residues := by decide +kernel
  obtain ⟨k, hk⟩ := tab a
  have hmod := ((Int.mod_modEq m 36).add_right (k.val - 2 : ℤ)).eq
  rw [ha, hmod] at hk
  have hn : m + (k.val - 2 : ℤ) ∈ nodes := ⟨by omega, hk⟩
  refine (integerDist_le hn t).trans ?_
  have hk₀ : 0 ≤ (k.val : ℝ) := by positivity
  have hk₁ : (k.val : ℝ) ≤ 5 := by exact_mod_cast (show k.val ≤ 5 by omega)
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem nearest_node {t : ℝ} (ht : 0 ≤ t) :
    ∃ n ∈ nodes, integerDist nodes t = |t - n| ∧ (n : ℝ) ≤ t + 3 := by
  obtain ⟨n, hn, hd⟩ := integerDist_attained ⟨1, one_mem_nodes⟩ t
  have hd' := node_distance_le_three ht
  rw [hd, abs_le] at hd'
  exact ⟨n, hn, hd, by linarith [hd'.1]⟩

/-- Scalar constants in the interpolation and correction bounds. -/
def epsilon₀ : ℝ := 8 / 10 ^ 7
def epsilon : ℝ := 1 / 1000
def stableMargin : ℝ := 5 / 10 ^ 7

/-- Majorant of the input norm in the interpolation coordinates. -/
def jetMass : ℝ := 28 * epsilon * Real.exp (-40) / (1 - Real.exp (-1))

def correctionLoss : ℝ := 2 * jetMass * 1380000 * 40145

theorem jetMass_series :
    (∑' n : ℕ, 28 * epsilon * Real.exp (-((n : ℝ) + 40))) = jetMass := by
  have h : ∀ n : ℕ, -((n : ℝ) + 40) = -40 + (n : ℝ) * (-1) := by intro n; ring
  simp_rw [h, Real.exp_add, Real.exp_nat_mul, ← mul_assoc]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_neg_one_lt_half.trans (by norm_num))]
  rfl

theorem correctionLoss_lt : correctionLoss < 3 / 10 ^ 8 := by
  have he : Real.exp (-1) ≤ 368 / 1000 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
  have he₄₀ : Real.exp (-40) ≤ (368 / 1000 : ℝ) ^ 40 := by
    convert pow_le_pow_left₀ (Real.exp_pos _).le he 40 using 1
    rw [← Real.exp_nat_mul]
    norm_num
  have hd : 0 < 1 - Real.exp (-1) := by linarith
  unfold correctionLoss jetMass epsilon
  field_simp
  linarith

theorem scaled_margin : stableMargin < (3 / 4) * (epsilon₀ - correctionLoss) := by
  unfold stableMargin epsilon₀
  linarith [correctionLoss_lt]

theorem scaled_exponential : stableMargin * 9 < (3 / 4) * epsilon * Real.exp (-3) := by
  have he : (367 / 1000 : ℝ) ≤ Real.exp (-1) := le_trans (by norm_num)
    Real.exp_neg_one_gt_d9.le
  have he₃ := pow_le_pow_left₀ (by norm_num) he 3
  rw [← Real.exp_nat_mul] at he₃
  norm_num at he₃
  unfold stableMargin epsilon
  linarith

/-- The two terms obtained by Taylor expansion about a nearest node. -/
def correctedLowerBound (t : ℝ) (n : ℤ) : ℝ :=
  (epsilon₀ - correctionLoss) * (t - n) ^ 2 +
    (if n ∈ shells then 0 else epsilon * Real.exp (-(n : ℝ)))

/-- Compare the lower bound at any node with n ≤ t + 3 with the true-shell
weight. The two cases use different terms of the lower bound. -/
theorem corrected_lower_bound {t : ℝ} (ht : 0 ≤ t) {n : ℤ} (hn : (n : ℝ) ≤ t + 3) :
    stableMargin * Real.exp (-t) / (1 + t) * integerDist shells t ^ 2 ≤
      (3 / 4) * correctedLowerBound t n := by
  have hs : 0 < stableMargin := by norm_num [stableMargin]
  have h₀ : 0 < 1 + t := by linarith
  have h₁ : 0 ≤ stableMargin * Real.exp (-t) / (1 + t) := by positivity
  unfold correctedLowerBound
  by_cases h : n ∈ shells
  · rw [ite_eq_left h, add_zero, ← mul_assoc]
    have hc : stableMargin * Real.exp (-t) / (1 + t) ≤ stableMargin := by
      rw [div_le_iff₀ h₀]
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)).trans
        (by linarith)) hs.le
    have hd := pow_le_pow_left₀ (integerDist_nonneg shells t) (integerDist_le h t) 2
    rw [sq_abs] at hd
    exact mul_le_mul (hc.trans scaled_margin.le) hd (sq_nonneg _) (hs.le.trans scaled_margin.le)
  · rw [ite_eq_right h, mul_add]
    have hpos : 0 < epsilon₀ - correctionLoss := by linarith [scaled_margin]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ stableMargin * Real.exp (-t) / (1 + t) * (9 * (1 + t)) :=
        mul_le_mul_of_nonneg_left (shell_distance_sq_le ht) h₁
      _ = stableMargin * 9 * Real.exp (-t) := by field_simp
      _ ≤ (3 / 4) * epsilon * Real.exp (-3) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right scaled_exponential.le (Real.exp_pos _).le
      _ = (3 / 4) * (epsilon * Real.exp (-3 + -t)) := by rw [Real.exp_add]; ring
      _ ≤ (3 / 4) * (epsilon * Real.exp (-(n : ℝ))) := by
        have he : 0 ≤ epsilon := by norm_num [epsilon]
        gcongr
        linarith

/-- The spectral weight from §6 at t = β|ξ|². The distance is measured
after rescaling both its argument and the shell set by 1/β. -/
def stabilityWeight (t : ℝ) : ℝ :=
  Real.exp (-(Real.pi * (17 / 50) + 1) * t) / (1 + t) *
    Metric.infDist ((Real.sqrt 3 / 2)⁻¹ • t)
      ((Real.sqrt 3 / 2)⁻¹ • ((Int.cast : ℤ → ℝ) '' shells)) ^ 2

theorem stabilityWeight_eq (t : ℝ) :
    stabilityWeight t =
      Real.exp (-Real.pi * (17 / 50) * t) *
      (Real.exp (-t) / (1 + t) * (4 / 3) * integerDist shells t ^ 2) := by
  have hβ : ‖(Real.sqrt 3 / 2)⁻¹‖ ^ 2 = (4 / 3 : ℝ) := by
    rw [Real.norm_eq_abs, sq_abs, inv_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [stabilityWeight, infDist_smul₀, mul_pow, hβ, integerDist,
    show -(Real.pi * (17 / 50) + 1) * t = -Real.pi * (17 / 50) * t + -t by ring,
    Real.exp_add]
  ring

/-- Pointwise stability comparison at a nearest node for every nonnegative
radial parameter, including the origin. -/
theorem stability_comparison {t : ℝ} (ht : 0 ≤ t) :
    ∃ n ∈ nodes, integerDist nodes t = |t - n| ∧
      (5 / 10 ^ 7 : ℝ) * stabilityWeight t ≤
        Real.exp (-Real.pi * (17 / 50) * t) * correctedLowerBound t n := by
  obtain ⟨n, hn, he, hle⟩ := nearest_node ht
  refine ⟨n, hn, he, ?_⟩
  rw [stabilityWeight_eq, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h := corrected_lower_bound ht hle
  rw [mul_div_assoc] at h
  unfold stableMargin at h
  linarith

theorem stabilityWeight_zero_on_shells {n : ℤ} (hn : n ∈ shells) :
    stabilityWeight n = 0 := by
  have hd : integerDist shells n = 0 :=
    Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hn)
  simp [stabilityWeight_eq, hd]

end
end TriangularVortexLattices.ExactCertificates
