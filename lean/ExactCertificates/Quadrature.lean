import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

-- Adapted from Xulei Sun, SQ/Num/Quad.lean (Apache-2.0). See THIRD_PARTY.md.
open Complex Metric
open scoped Real

namespace TriangularVortexLattices.ExactCertificates.Quadrature

lemma integral_shift_pow (c r : ℝ) (k : ℕ) :
    ∫ t in c - r..c + r, (t - c) ^ k = r ^ (k + 1) * ∫ y in (-1 : ℝ)..1, y ^ k := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => t ^ k) c, integral_pow, integral_pow]
  have h1 : c - r - c = -r := by ring
  have h2 : c + r - c = r := by ring
  rw [h1, h2, neg_pow r (k + 1), neg_pow (1 : ℝ) (k + 1), one_pow, mul_one]
  ring

theorem quad_error {f : ℂ → ℂ} {c r R M ε : ℝ} (hr : 0 < r) (hR : r < R)
    (hf : ∀ t ∈ closedBall (c : ℂ) R, DifferentiableAt ℂ f t)
    (hM : ∀ t ∈ closedBall (c : ℂ) R, ‖f t‖ ≤ M) {n D : ℕ} (x w : ℕ → ℝ)
    (hx : ∀ i < n, |x i| ≤ 1)
    (hmom : ∀ k < D, |∑ i ∈ Finset.range n, w i * x i ^ k - ∫ y in (-1 : ℝ)..1, y ^ k| ≤ ε) :
    ‖(∫ t in c - r..c + r, f t) -
        ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * f ((c + r * x i : ℝ) : ℂ)‖ ≤
      r * M * ((2 + ∑ i ∈ Finset.range n, |w i|) * ((r / R) ^ D / (1 - r / R)) +
        ε * ∑ k ∈ Finset.range D, (r / R) ^ k) := by
  have hR0 : 0 < R := hr.trans hR
  have hq0 : 0 ≤ r / R := (div_pos hr hR0).le
  have hq1 : r / R < 1 := (div_lt_one hR0).mpr hR
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_closedBall_self hR0.le))
  set a : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k f c with ha
  have hdcl : DiffContOnCl ℂ f (ball (c : ℂ) R) := by
    refine ⟨fun t ht => (hf t (ball_subset_closedBall ht)).differentiableWithinAt, ?_⟩
    rw [closure_ball _ hR0.ne']
    exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hak : ∀ k, ‖a k‖ ≤ M / R ^ k := by
    intro k
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR0 hdcl
      (fun z hz => hM z (sphere_subset_closedBall hz))
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [ha]
    dsimp only
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    rw [inv_mul_le_iff₀ hfac, ← mul_div_assoc]
    exact h
  have hsum : ∀ t : ℝ, |t - c| ≤ r → HasSum (fun k => a k * ((t : ℂ) - c) ^ k) (f t) := by
    intro t ht
    have htb : (t : ℂ) ∈ ball (c : ℂ) R := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_le_of_lt ht hR
    have h := Complex.hasSum_taylorSeries_on_ball (f := f) (c := (c : ℂ)) (r := R)
      (fun z hz => (hf z (ball_subset_closedBall hz)).differentiableWithinAt) htb
    refine h.congr_fun fun k => ?_
    rw [ha]
    simp only [smul_eq_mul]
    ring
  set P : ℝ → ℂ := fun t => ∑ k ∈ Finset.range D, a k * ((t : ℂ) - c) ^ k with hP
  set E : ℝ := M * ((r / R) ^ D / (1 - r / R)) with hE
  have htail : ∀ t : ℝ, |t - c| ≤ r → ‖f t - P t‖ ≤ E := by
    intro t ht
    have h := (hasSum_nat_add_iff' D).mpr (hsum t ht)
    have hg : HasSum (fun k => M * (r / R) ^ D * (r / R) ^ k) E := by
      have h' := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (M * (r / R) ^ D)
      have e : M * (r / R) ^ D * (1 - r / R)⁻¹ = E := by rw [hE]; ring
      rwa [e] at h'
    refine h.norm_le_of_bounded hg fun k => ?_
    have hb : ‖((t : ℂ) - c)‖ ≤ r := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact ht
    rw [norm_mul, norm_pow]
    refine (mul_le_mul (hak (k + D)) (pow_le_pow_left₀ (norm_nonneg _) hb _)
      (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← pow_add, add_comm D k, div_pow]
    ring
  have hfc : ContinuousOn (fun t : ℝ => f t) (Set.uIcc (c - r) (c + r)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have htb : (t : ℂ) ∈ closedBall (c : ℂ) R := by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have : |t - c| ≤ r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
    exact ((hf _ htb).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hPc : Continuous P := by rw [hP]; fun_prop
  have hint : IntervalIntegrable (fun t : ℝ => f t) MeasureTheory.volume (c - r) (c + r) :=
    hfc.intervalIntegrable
  -- integral of the remainder
  have h1 : ‖(∫ t in c - r..c + r, f t) - ∫ t in c - r..c + r, P t‖ ≤ E * (2 * r) := by
    rw [← intervalIntegral.integral_sub hint (hPc.intervalIntegrable _ _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := E)
      (f := fun t : ℝ => f t - P t) (a := c - r) (b := c + r) (fun t ht => ?_)
    · refine h.trans (le_of_eq ?_)
      rw [show c + r - (c - r) = 2 * r by ring, abs_of_pos (by linarith)]
    · rw [Set.uIoc_of_le (by linarith)] at ht
      exact htail t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  -- sum of the remainder
  have h2 : ‖(∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * f ((c + r * x i : ℝ) : ℂ)) -
      ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * P (c + r * x i)‖ ≤
      r * (∑ i ∈ Finset.range n, |w i|) * E := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    refine mul_le_mul_of_nonneg_left (htail _ ?_) (by positivity)
    rw [show c + r * x i - c = r * x i by ring, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (hx i (Finset.mem_range.mp hi))
  -- the polynomial part
  have h3 : ‖(∫ t in c - r..c + r, P t) -
      ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * P (c + r * x i)‖ ≤
      r * M * (ε * ∑ k ∈ Finset.range D, (r / R) ^ k) := by
    have eI : (∫ t in c - r..c + r, P t) = ∑ k ∈ Finset.range D,
        a k * ((r ^ (k + 1) * ∫ y in (-1 : ℝ)..1, y ^ k : ℝ) : ℂ) := by
      rw [hP]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul, ← integral_shift_pow c r k,
          ← intervalIntegral.integral_ofReal]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        push_cast; ring
      · intro k _
        exact (by fun_prop : Continuous fun t : ℝ => a k * ((t : ℂ) - c) ^ k).intervalIntegrable _ _
    have eS : (∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * P (c + r * x i)) =
        ∑ k ∈ Finset.range D,
          a k * ((r ^ (k + 1) * ∑ i ∈ Finset.range n, w i * x i ^ k : ℝ) : ℂ) := by
      rw [hP]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ((c + r * x i : ℝ) : ℂ) - (c : ℂ) = (r : ℂ) * (x i : ℂ) := by push_cast; ring
      rw [e, mul_pow]
      push_cast
      ring
    rw [eI, eS, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← mul_sub, ← Complex.ofReal_sub, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr _), abs_sub_comm]
    have hm := hmom k (Finset.mem_range.mp hk)
    have hε : 0 ≤ ε := (abs_nonneg _).trans hm
    refine (mul_le_mul (hak k) (mul_le_mul_of_nonneg_left hm (pow_pos hr _).le)
      (by positivity) (by positivity)).trans (le_of_eq ?_)
    rw [div_pow, pow_succ]
    ring
  have key : (∫ t in c - r..c + r, f t) -
      ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * f ((c + r * x i : ℝ) : ℂ) =
      ((∫ t in c - r..c + r, f t) - ∫ t in c - r..c + r, P t) +
      ((∫ t in c - r..c + r, P t) -
        ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * P (c + r * x i)) -
      ((∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * f ((c + r * x i : ℝ) : ℂ)) -
        ∑ i ∈ Finset.range n, ((r * w i : ℝ) : ℂ) * P (c + r * x i)) := by ring
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add h1 h3) h2).trans (le_of_eq ?_)
  rw [hE]; ring


end TriangularVortexLattices.ExactCertificates.Quadrature
