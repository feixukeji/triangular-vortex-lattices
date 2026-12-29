import ExactCertificates.Contact
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Limits of the Laguerre spectrum

For every Laguerre order the normalized test is the contact exponential
times a polynomial. Its jets are absolutely summable, and the second
derivative is bounded on the positive half-line. The interpolation estimate
thus applies uniformly in both the flux and the shape of the torus.
-/
noncomputable section
open SQ SQ.Torus Filter Polynomial
open scoped Real Topology
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation

namespace Vortex

namespace LaguerreTest

def poly (j : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (j+1),
    monomial k ((j.choose k : ℝ) * (-(2*π/beta))^k / k.factorial)

theorem poly_eval (j : ℕ) (t : ℝ) : (poly j).eval t = laguerre j (2*π/beta*t) := by
  rw [poly, eval_finsetSum, laguerre]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_monomial, ← neg_mul, mul_pow]
  ring

theorem poly_bound (p : ℝ[X]) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |p.eval t| ≤ C * Real.exp (r*t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C,hC,hp⟩ := hp
    obtain ⟨D,hD,hq⟩ := hq
    refine ⟨C+D,add_nonneg hC hD,fun t ht => ?_⟩
    rw [eval_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hp t ht) (hq t ht))
  | monomial n a =>
    refine ⟨|a| * n.factorial / r^n, by positivity, fun t ht => ?_⟩
    rw [eval_monomial, abs_mul, abs_pow, abs_of_nonneg ht]
    have h := Real.pow_div_factorial_le_exp (r*t) (by positivity) n
    rw [div_le_iff₀ (by positivity), mul_pow] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg a)]

theorem smooth (p : ℝ[X]) : ContDiff ℝ 2 (fun t => p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a => simp only [eval_monomial]; fun_prop

def test (p : ℝ[X]) (t : ℝ) : ℝ := Contact.g t * p.eval t

def step (p : ℝ[X]) := Polynomial.C (-Contact.rate) * p + p.derivative

theorem test_smooth (p : ℝ[X]) : ContDiff ℝ 2 (test p) := Contact.g_smooth.mul (smooth p)

theorem test_deriv (p : ℝ[X]) : deriv (test p) = test (step p) := by
  funext t
  have h := ((Contact.g_deriv t).mul (p.hasDerivAt t)).deriv
  change deriv (test p) t = _ at h
  rw [h, test, step, eval_add, eval_mul, eval_C]
  ring

theorem test_second (p : ℝ[X]) : iteratedDeriv 2 (test p) = test (step (step p)) := by
  rw [show (2:ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, test_deriv, test_deriv]

theorem curvature (p : ℝ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |iteratedDeriv 2 (test p) t| ≤ C := by
  obtain ⟨C,hC,hp⟩ := poly_bound (step (step p)) Contact.rate_pos
  refine ⟨C,hC,fun t ht => ?_⟩
  rw [test_second,test,Contact.g,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (hp t ht) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

theorem jets (p : ℝ[X]) : Summable (cancelNorm (test p)) := by
  let r := (Contact.rate - 1) / 2
  have hr : 0 < r := by unfold r; linarith [Contact.rate_gt_one]
  obtain ⟨C,hC,hp⟩ := poly_bound p hr
  obtain ⟨D,hD,hd⟩ := poly_bound (step p) hr
  have hs := (summable_geometric_of_lt_one (Real.exp_pos (-r)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))).mul_left (42 * max C D)
  refine hs.of_nonneg_of_le (fun _ => jetNorm_nonneg _ _ _) ?_
  intro k
  rw [cancelNorm_eq]
  split
  next hn =>
    refine (jetNorm_bound hn _ _).trans ?_
    rw [Int.cast_natCast,test_deriv]
    have hmax : max |test p k| |test (step p) k| ≤
        Contact.g k * (max C D * Real.exp (r*k)) := by
      simp only [test, abs_mul, abs_of_pos (show 0 < Contact.g k from Real.exp_pos _)]
      exact max_le
        (mul_le_mul_of_nonneg_left ((hp k (by positivity)).trans
          (mul_le_mul_of_nonneg_right (le_max_left C D) (Real.exp_pos _).le)) (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left ((hd k (by positivity)).trans
          (mul_le_mul_of_nonneg_right (le_max_right C D) (Real.exp_pos _).le)) (Real.exp_pos _).le)
    refine (mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq ?_
    rw [Contact.g, ← Real.exp_nat_mul, show (k:ℝ)*(-r) = k + -Contact.rate*k + r*k by
      unfold r; ring, Real.exp_add, Real.exp_add]
    ring
  next => positivity

theorem restore_test (j : ℕ) : restore (test (poly j)) = lagWeight j := by
  funext x
  rw [restore_vortex, test, poly_eval, ← mul_assoc, ← restore_vortex, Contact.restore_g,
    lagWeight, show (2*π/beta)*(beta*x) = 2*π*x by have := beta_pos; field_simp]

end LaguerreTest

open LaguerreTest

variable (I : FiniteInverse (-1))

include I in
theorem lagWeight_bound (j : ℕ) :
    ∃ C : ℝ, ∀ {T : Torus} (u : State T),
      |B u j - theta triTorus (lagWeight j)| ≤ C * nodeGap u := by
  obtain ⟨C,_,hc⟩ := curvature (poly j)
  refine ⟨estimate (test (poly j)) C, ?_⟩
  intro T u
  have h := deficit_estimate I (test (poly j)) (test_smooth _) (jets _) hc
    (fun v => by rw [restore_test]; exact summable_lagWeight v j) u
  rw [restore_test] at h
  exact h

include I in
theorem lagWeight_limit {ι : Type*} {l : Filter ι} {T : ι → Torus}
    (u : ∀ i, State (T i)) (hg : Tendsto (fun i => nodeGap (u i)) l (𝓝 0)) (j : ℕ) :
    Tendsto (fun i => B (u i) j) l (𝓝 (theta triTorus (lagWeight j))) := by
  obtain ⟨C,hC⟩ := lagWeight_bound I j
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa using hg.const_mul C)
  intro i
  rw [Real.dist_eq]
  exact hC (u i)

include I in
/-- The missing angular modes vanish along every sequence of shrinking node gaps. -/
theorem B_limit {ι : Type*} {l : Filter ι} {T : ι → Torus}
    (u : ∀ i, State (T i)) (hg : Tendsto (fun i => nodeGap (u i)) l (𝓝 0)) (m : ℕ) :
    Tendsto (fun i => B (u i) (6*m+4)) l (𝓝 0) := by
  obtain ⟨v⟩ := state_nonempty triTorus
  have hv := triangular_on_triTorus v
  have h := lagWeight_limit I u hg (6*m+4)
  rw [← triangular_spectrum v hv, ← B, B_triangular v hv m] at h
  exact h

end Vortex
