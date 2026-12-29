import ExactCertificates.TaylorCheck
import Mathlib.Algebra.Polynomial.Roots

/-!
# Exact double zeros of the parameter tests

The cleared residual is a polynomial in z. Values and slopes at a node
give two polynomials which vanish on the entire positive half-line.
Uniqueness of their coefficients supplies the two exact zero Taylor
coefficients removed from each sign test.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Elimination Set Filter
open scoped Topology
namespace Compact

set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

def test (k : Profile) (p : ℕ → ℝ → ℝ) (r : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => t*p 0 t + r t
  | j+1 =>
      if j < degreeBound k then fun t => interiorTest k t (r t) (fun l => p l t) j
      else fun t => p (degreeBound k) t + r t

def testWeight (k : Profile) : ℕ → ℝ
  | 0 => weight k 0
  | j+1 =>
      if j < degreeBound k then weight k (j+1) + weight k j else weight k (degreeBound k)

theorem testWeight_pos (k : Profile) (j : ℕ) : 0 < testWeight k j := by
  cases j with
  | zero => exact weight_pos k (Nat.zero_le _)
  | succ j =>
    rw [testWeight]
    split
    next hj => exact add_pos (weight_pos k hj) (weight_pos k hj.le)
    next => exact weight_pos _ le_rfl

def mixed (k : Profile) (p : ℕ → ℝ → ℝ) (r : ℝ → ℝ) (z t : ℝ) :=
  average k z (fun j => p j t) + (1+z)/(t+z)*r t

private theorem combine (k : Profile) (p : ℕ → ℝ → ℝ) (r : ℝ → ℝ) (t z : ℝ) :
    (∑ j ∈ Finset.range (degreeBound k+2), testWeight k j * test k p r j t * z^j) =
    ∑ j ∈ Finset.range (degreeBound k+1),
      (weight k j*(t*p j t+r t)*z^j + weight k j*(p j t+r t)*z^(j+1)) := by
  let a (j : ℕ) := weight k j*(t*p j t+r t)*z^j
  let b (j : ℕ) := weight k j*(p j t+r t)*z^(j+1)
  change _ = ∑ j ∈ Finset.range (degreeBound k+1), (a j + b j)
  rw [Finset.sum_add_distrib,Finset.sum_range_succ' a,Finset.sum_range_succ b,
    Finset.sum_range_succ' (n := degreeBound k+1),Finset.sum_range_succ (n := degreeBound k)]
  have he (j : ℕ) (hj : j ∈ Finset.range (degreeBound k)) :
      testWeight k (j+1) * test k p r (j+1) t * z^(j+1) = a (j+1) + b j := by
    have h := Finset.mem_range.mp hj
    have hw := add_pos (weight_pos k (show j+1 ≤ degreeBound k from h)) (weight_pos k h.le)
    simp only [testWeight,test,h,ite_true,interiorTest,a,b]
    field_simp
    ring
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib]
  have he₀ : testWeight k 0 * test k p r 0 t * z^0 = a 0 := rfl
  have he₁ : testWeight k (degreeBound k+1) * test k p r (degreeBound k+1) t *
      z^(degreeBound k+1) = b (degreeBound k) := by simp [testWeight,test,b]
  rw [he₀,he₁]
  ring

theorem cleared (k : Profile) (p : ℕ → ℝ → ℝ) (r : ℝ → ℝ)
    {t z : ℝ} (ht : 0 ≤ t) (hz : 0 < z) :
    (∑ j ∈ Finset.range (degreeBound k+2), testWeight k j * test k p r j t * z^j) =
    ((t+z)*Polynomial.aeval z (denominator k)) * mixed k p r z t := by
  rw [combine,mixed,average]
  have he : (1+z)/(t+z)*r t =
      (∑ j ∈ Finset.range (degreeBound k+1), basisWeight k z j * ((1+z)/(t+z)*r t)) := by
    rw [← Finset.sum_mul,basisWeight_sum k hz.le,one_mul]
  conv_rhs => enter [2,2]; rw [he]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  have hD := denominator_pos k hz.le
  have hp := add_pos_of_nonneg_of_pos ht hz
  apply Finset.sum_congr rfl
  intro j _
  unfold weight basisWeight
  rw [pow_succ]
  field_simp
  ring

open Polynomial in
private theorem zero_coeff {n : ℕ} {a : ℕ → ℝ}
    (h : ∀ z : ℝ, 0 < z → ∑ j ∈ Finset.range n, a j * z^j = 0) {j : ℕ} (hj : j < n) :
    a j = 0 := by
  let P : ℝ[X] := ∑ i ∈ Finset.range n, Polynomial.C (a i) * X^i
  have he : P = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.Ioi_infinite (0:ℝ)).mono
    intro z hz
    change P.eval z = 0
    simpa only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using h z hz
  have hc := congrArg (fun p : ℝ[X] => p.coeff j) he
  simpa only [P,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,hj,
    ite_true,coeff_zero] using hc

theorem test_double_zero (k : Profile) (p : ℕ → ℝ → ℝ) (r : ℝ → ℝ)
    {x : ℝ} (hx : 0 < x)
    (hd : ∀ j < degreeBound k + 2, DifferentiableAt ℝ (test k p r j) x)
    (h : ∀ z, 0 < z → mixed k p r z x = 0 ∧ HasDerivAt (mixed k p r z) 0 x)
    {j : ℕ} (hj : j < degreeBound k+2) :
    test k p r j x = 0 ∧ deriv (test k p r j) x = 0 := by
  let Q (z t : ℝ) :=
    ∑ l ∈ Finset.range (degreeBound k+2), testWeight k l * test k p r l t * z^l
  have hv (z : ℝ) (hz : 0 < z) : Q z x = 0 := by
    unfold Q
    rw [cleared k p r hx.le hz,(h z hz).1,mul_zero]
  have hs (z : ℝ) (hz : 0 < z) :
      (∑ l ∈ Finset.range (degreeBound k+2), testWeight k l * deriv (test k p r l) x * z^l) = 0 := by
    have hq : HasDerivAt (Q z)
        (∑ l ∈ Finset.range (degreeBound k+2), testWeight k l * deriv (test k p r l) x * z^l) x :=
      HasDerivAt.fun_sum (fun l hl =>
        (((hd l (Finset.mem_range.mp hl)).hasDerivAt.const_mul (testWeight k l)).mul_const (z^l)))
    have hq' := (((hasDerivAt_id' x).add_const z).mul_const
      (Polynomial.aeval z (denominator k))).mul (h z hz).2
    rw [(h z hz).1,mul_zero,mul_zero,add_zero] at hq'
    apply hq.unique
    apply hq'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with t ht
    exact cleared k p r ht.le hz
  have hp := (testWeight_pos k j).ne'
  exact ⟨(mul_eq_zero.mp (zero_coeff (a := fun l => testWeight k l * test k p r l x) hv hj)).resolve_left hp,
    (mul_eq_zero.mp (zero_coeff (a := fun l => testWeight k l * deriv (test k p r l) x) hs hj)).resolve_left hp⟩

end Compact
end
end TriangularVortexLattices.ExactCertificates
