module

public import ExactCertificates.NodeBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The periodic product and the actual node derivatives of §8

At an interpolation node, factor off the double zero before using the
Leibniz rule. The logarithmic derivative of the remaining product is the
finite cotangent sum bounded in NodeBounds.
-/

@[expose] public section
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real

theorem periodicProduct_periodic : Function.Periodic periodicProduct 36 := by
  intro t
  apply Finset.prod_congr rfl
  intro j _
  rw [show π/36*(t+36-j) = π/36*(t-j)+π by ring, sin_add_pi]
  ring

theorem periodicProduct_nonneg (t : ℝ) : 0 ≤ periodicProduct t :=
  Finset.prod_nonneg (fun _ _ => sq_nonneg _)

theorem periodicProduct_smooth (n : ℕ) : ContDiff ℝ n periodicProduct := by
  unfold periodicProduct
  fun_prop

private def sine (r : ℤ) (t : ℝ) := 2 * sin (π / 36 * (t - r))
private def term (r : ℤ) : ℝ → ℝ := sine r * sine r
private def rest (r : ℤ) : ℝ → ℝ := ∏ j ∈ residues.erase r, term j

private theorem term_smooth (n : ℕ) (r : ℤ) : ContDiff ℝ n (term r) := by
  have h : ContDiff ℝ n (sine r) := by unfold sine; fun_prop
  exact h.mul h

private theorem rest_smooth (n : ℕ) (r : ℤ) : ContDiff ℝ n (rest r) :=
  contDiff_prod' (fun j _ => term_smooth n j)

private theorem split_product {r : ℤ} (hr : r ∈ residues) :
    periodicProduct = term r * rest r := by
  funext t
  unfold periodicProduct
  rw [← Finset.mul_prod_erase _ _ hr]
  simp only [term, rest, sine, Pi.mul_apply, Finset.prod_apply, sq]

private theorem nodeQ_rest (r : ℤ) : nodeQ r = 4 * (π/36)^2 * rest r r := by
  simp only [nodeQ, rest, Finset.prod_apply, term, sine, Pi.mul_apply, sq]

private theorem rest_nonzero {r : ℤ} (hr : r ∈ residues) : rest r r ≠ 0 := by
  have h : 0 < nodeQ r := (by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hr)
  rw [nodeQ_rest] at h
  exact right_ne_zero_of_mul h.ne'

private theorem sine_deriv (j : ℤ) :
    deriv (sine j) = fun t => 2 * (cos (π/36 * (t - j)) * (π/36)) := by
  funext t
  have h := ((((hasDerivAt_id' t).sub_const (j:ℝ)).const_mul (π/36)).sin.const_mul 2)
  unfold sine
  simpa only [mul_one] using h.deriv

private theorem sine_jets (r : ℤ) :
    sine r r = 0 ∧ iteratedDeriv 1 (sine r) r = 2 * (π/36) ∧
    iteratedDeriv 2 (sine r) r = 0 := by
  refine ⟨by simp [sine], ?_, ?_⟩
  · simp [sine_deriv]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, sine_deriv]
    have h := (((((hasDerivAt_id' (r:ℝ)).sub_const (r:ℝ)).const_mul (π/36)).cos.mul_const
      (π/36)).const_mul 2)
    simpa using h.deriv

private theorem term_jets (r : ℤ) :
    term r r = 0 ∧ iteratedDeriv 1 (term r) r = 0 ∧
    iteratedDeriv 2 (term r) r = 8 * (π/36)^2 ∧ iteratedDeriv 3 (term r) r = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := sine_jets r
  have hs (n : ℕ) : ContDiffAt ℝ n (sine r) r := by unfold sine; fun_prop
  unfold term
  refine ⟨by simp [h₀], ?_, ?_, ?_⟩
  all_goals
    rw [iteratedDeriv_mul (hs _) (hs _)]
    norm_num [Finset.sum_range_succ, Nat.choose, h₀, h₁, h₂]
  ring

private theorem residue_jets {r : ℤ} (hr : r ∈ residues) :
    periodicProduct r = 0 ∧ iteratedDeriv 1 periodicProduct r = 0 ∧
    iteratedDeriv 2 periodicProduct r = 2 * nodeQ r ∧
    iteratedDeriv 3 periodicProduct r = 24 * (π/36)^2 * deriv (rest r) r := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := term_jets r
  rw [iteratedDeriv_one] at h₁
  rw [split_product hr, nodeQ_rest]
  refine ⟨by simp [h₀], ?_, ?_, ?_⟩
  all_goals
    rw [iteratedDeriv_mul (term_smooth _ _).contDiffAt (rest_smooth _ _).contDiffAt]
    norm_num [Finset.sum_range_succ, Nat.choose, h₀, h₁, h₂, h₃]
  all_goals ring_nf
  simp

private theorem term_logDeriv {j r : ℤ} (hne : term j r ≠ 0) :
    logDeriv (term j) r = nodeCot (r-j) := by
  have h : sine j r ≠ 0 := left_ne_zero_of_mul hne
  have hd : DifferentiableAt ℝ (sine j) r := by unfold sine; fun_prop
  rw [term, logDeriv_mul _ h h hd hd, logDeriv_apply, sine_deriv, nodeCot, Int.cast_sub]
  unfold sine
  ring

private theorem residue_third {r : ℤ} (hr : r ∈ residues) :
    iteratedDeriv 3 periodicProduct r / (6 * nodeQ r) =
      ∑ j ∈ residues.erase r, nodeCot (r-j) := by
  have h := rest_nonzero hr
  have hn : ∀ j ∈ residues.erase r, term j r ≠ 0 := by
    unfold rest at h
    rw [Finset.prod_apply] at h
    exact Finset.prod_ne_zero_iff.mp h
  have hd (j : ℤ) (_ : j ∈ residues.erase r) : DifferentiableAt ℝ (term j) r :=
    (term_smooth 1 j).differentiable (by simp) _
  calc
    _ = logDeriv (rest r) r := by
      rw [(residue_jets hr).2.2.2, nodeQ_rest, logDeriv_apply]
      field_simp
      ring
    _ = _ := by
      rw [rest, logDeriv_prod hn hd]
      exact Finset.sum_congr rfl (fun j hj => term_logDeriv (hn j hj))

theorem periodicProduct_jet_periodic (k : ℕ) (n : ℤ) :
    iteratedDeriv k periodicProduct n = iteratedDeriv k periodicProduct (↑(n % 36)) := by
  let a : ℝ := (n/36:ℤ) • (36:ℝ)
  have he : (fun t => periodicProduct (t+a)) = periodicProduct :=
    funext (periodicProduct_periodic.zsmul (n/36))
  have ht : ((n % 36:ℤ) : ℝ) + a = n := by
    unfold a
    rw [zsmul_eq_mul]
    exact_mod_cast (show n % 36 + n / 36 * 36 = n by omega)
  have h := congrFun (iteratedDeriv_comp_add_const k periodicProduct a) ((n%36:ℤ):ℝ)
  rw [he] at h
  exact h.trans (congrArg (iteratedDeriv k periodicProduct) ht) |>.symm

/-- The actual values and derivatives in the interpolation coordinates. -/
theorem periodicProduct_jets {n : ℤ} (hn : n % 36 ∈ residues) :
    periodicProduct n = 0 ∧ deriv periodicProduct n = 0 ∧
    iteratedDeriv 2 periodicProduct n / 2 = nodeQ (n%36) ∧
    1/7 < iteratedDeriv 2 periodicProduct n / 2 ∧
    |iteratedDeriv 3 periodicProduct n / (6 * nodeQ (n%36))| < 3 := by
  obtain ⟨hv,hd,hq,_⟩ := residue_jets hn
  have hv' := periodicProduct_jet_periodic 0 n
  have hd' := periodicProduct_jet_periodic 1 n
  rw [iteratedDeriv_zero] at hv'
  rw [iteratedDeriv_one] at hd hd'
  rw [periodicProduct_jet_periodic 2 n, periodicProduct_jet_periodic 3 n, hq, residue_third hn]
  exact ⟨hv'.trans hv, hd'.trans hd, by ring, by linarith [nodeQ_lower hn], nodeCot_sum hn⟩

end
end TriangularVortexLattices.ExactCertificates
