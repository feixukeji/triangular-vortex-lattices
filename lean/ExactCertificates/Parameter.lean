import ExactCertificates.Elimination
import ExactIntegration.Moments
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Polynomial expansion of the finite value and slope rows

Each row below is independent of z. Both orders of pole at each one
of the 37 nodes, and all four terms of the cubic, are reconstructed
in the common positive basis for every z > 0.
-/
namespace TriangularVortexLattices.ExactCertificates.Elimination
open Polynomial Vortex
noncomputable section

def row (k : Profile) (P : ℤ[X]) (i : ℕ) := (P.coeff i : ℝ) / weight k i

theorem average_row (k : Profile) {z : ℝ} (hz : 0 ≤ z)
    (P : ℤ[X]) (hp : P.natDegree ≤ degreeBound k) :
    average k z (row k P) = aeval z P / aeval z (denominator k) :=
  basisWeight_reconstruct k hz P hp

theorem average_const (k : Profile) {z : ℝ} (hz : 0 ≤ z) (c : ℝ) :
    average k z (fun _ => c) = c := by
  rw [average, ← Finset.sum_mul, basisWeight_sum k hz, one_mul]

theorem average_add (k : Profile) (z : ℝ) (f g : ℕ → ℝ) :
    average k z (fun i => f i + g i) = average k z f + average k z g := by
  simp only [average,mul_add,Finset.sum_add_distrib]

theorem average_smul (k : Profile) (z c : ℝ) (f : ℕ → ℝ) :
    average k z (fun i => c * f i) = c * average k z f := by
  unfold average
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem average_sub (k : Profile) (z : ℝ) (f g : ℕ → ℝ) :
    average k z (fun i => f i - g i) = average k z f - average k z g := by
  simp only [average,mul_sub,Finset.sum_sub_distrib]

theorem denominator_ne (k : Profile) : denominator k ≠ 0 := by
  intro he
  have h := denominator_pos k (le_refl (0:ℝ))
  simp [he] at h

private theorem degree_linear (n : ℤ) : (Polynomial.C n + X).natDegree = 1 := by
  rw [add_comm,natDegree_X_add_C]

private theorem degree_one : (1 + X : ℤ[X]).natDegree = 1 := by
  simpa using degree_linear 1

private theorem linear_ne (n : ℤ) : Polynomial.C n + X ≠ 0 := by
  intro he
  have h := degree_linear n
  rw [he,natDegree_zero] at h
  omega

private theorem one_ne : (1 + X : ℤ[X]) ≠ 0 := by simpa using linear_ne 1

theorem node_rows (k : Profile) {n : ℤ} (hn : n ∈ finiteNodes) :
    ∃ P Q : ℤ[X], P.natDegree ≤ degreeBound k ∧ Q.natDegree ≤ degreeBound k ∧
      ∀ z : ℝ, 0 < z →
      average k z (row k P) = (1+z)/(n+z) ∧
      average k z (row k Q) = (1+z)/(n+z)^2 := by
  obtain ⟨P,Q,hP,hQ⟩ := node_divisions k hn
  have hP₀ : P ≠ 0 := by
    intro he
    rw [he,zero_mul] at hP
    exact mul_ne_zero (denominator_ne k) one_ne hP
  have hQ₀ : Q ≠ 0 := by
    intro he
    apply hP₀
    rw [hQ,he,zero_mul]
  have hp := congrArg natDegree hP
  rw [natDegree_mul (denominator_ne k) one_ne,denominator_degree,degree_one,
    natDegree_mul hP₀ (linear_ne n),degree_linear] at hp
  have hq := congrArg natDegree hQ
  rw [natDegree_mul hQ₀ (linear_ne n),degree_linear] at hq
  have hp' : P.natDegree ≤ degreeBound k := by omega
  have hq' : Q.natDegree ≤ degreeBound k := by omega
  refine ⟨P,Q,hp',hq', fun z hz => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast ((mem_finiteNodes n).mp hn).1.1
  have hd := denominator_pos k hz.le
  have hu := congrArg (aeval z) hP
  have hv := congrArg (aeval z) hQ
  simp only [map_mul,map_add,map_one,aeval_X,aeval_C,algebraMap_int_eq] at hu hv
  rw [average_row k hz.le _ hp',average_row k hz.le _ hq']
  constructor
  · rw [div_eq_div_iff hd.ne' (by positivity)]
    linear_combination -hu
  · rw [div_eq_div_iff hd.ne' (by positivity)]
    linear_combination -hu - ((n:ℝ)+z) * hv

theorem cubic_row (k : Profile) {j : ℕ} (hj : j ≤ 3) :
    ∃ P : ℤ[X], P.natDegree ≤ degreeBound k ∧
      ∀ z : ℝ, 0 < z → average k z (row k P) = s z ^ j := by
  obtain ⟨Q,hQ⟩ := cubic_divisions k hj
  have hQ₀ : Q ≠ 0 := by
    intro he
    apply denominator_ne k
    rw [hQ,he,mul_zero]
  have h := congrArg natDegree hQ
  rw [denominator_degree, natDegree_mul (pow_ne_zero _ one_ne) hQ₀, natDegree_pow,degree_one] at h
  have hp : (X^j*Q).natDegree ≤ degreeBound k := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hQ₀,natDegree_X_pow]
    omega
  refine ⟨_,hp,fun z hz => ?_⟩
  have hd := denominator_pos k hz.le
  rw [average_row k hz.le _ hp, s, div_pow,div_eq_div_iff hd.ne' (by positivity),hQ]
  simp only [map_mul,map_pow,map_add,map_one,aeval_X]
  ring

theorem polynomial_row (k : Profile) :
    ∃ v : ℕ → ℝ, ∀ z : ℝ, 0 < z → average k z v = p (s z) := by
  obtain ⟨A,_,hA⟩ := cubic_row k (show 1 ≤ 3 by decide)
  obtain ⟨B,_,hB⟩ := cubic_row k (show 2 ≤ 3 by decide)
  obtain ⟨C,_,hC⟩ := cubic_row k (show 3 ≤ 3 by decide)
  refine ⟨fun i => 73/400 + 17/250 * row k A i + 3/125 * row k B i +
    3/250 * row k C i, fun z hz => ?_⟩
  simp only [average_add,average_const k hz.le,average_smul,hA z hz,hB z hz,hC z hz,pow_one,p]

theorem value_and_slope (k : Profile) {n : ℤ} (hn : n ∈ finiteNodes)
    {R : ℝ → ℝ} {R' : ℝ} (hR : HasDerivAt R R' n) :
    ∃ v d : ℕ → ℝ, ∀ z : ℝ, 0 < z →
      (1+z)*R n/(n+z) = average k z v ∧
      HasDerivAt (fun t : ℝ => (1+z)*R t/(t+z)) (average k z d) n := by
  obtain ⟨P,Q,_,_,h⟩ := node_rows k hn
  refine ⟨fun i => R n * row k P i, fun i => R' * row k P i - R n * row k Q i,
    fun z hz => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast ((mem_finiteNodes n).mp hn).1.1
  obtain ⟨hp,hq⟩ := h z hz
  simp only [average_sub,average_smul,hp,hq]
  refine ⟨by ring,?_⟩
  convert (hR.const_mul (1+z)).div ((hasDerivAt_id' (n:ℝ)).add_const z)
    (show (n:ℝ)+z ≠ 0 by positivity) using 1
  field_simp
  <;> ring

end
end TriangularVortexLattices.ExactCertificates.Elimination
