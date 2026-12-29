import ExactCertificates.TaylorRows

/-!
# Exact integer coefficients of the four denominators

The denominator has nonnegative coefficients. Its value at one bounds
every coefficient, so one large integer evaluation suffices for the
whole row. Synthetic division gives the numerator rows without any
rounding, including both quotients at each interpolation node.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Polynomial Elimination Vortex.Repulsive
namespace Compact

set_option maxRecDepth 4800
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 520

private def nodeList : List ℤ :=
  [1,3,4,7,9,12,13,16,19,21,25,27,28,31,36,37,39,40,43,45,48,49,52,
   55,57,61,63,64,67,72,73,75,76,79,81,84,85]

private def extraList : Profile → List ℤ
  | .plus => [162,163,399,1180,1190]
  | .minus => [350,736,800,3950]
  | .upper | .lower => []

def denEval (k : Profile) (x : ℤ) : ℤ :=
  (1+x)^3 * (nodeList.map (fun n => (n+x)^2)).prod *
    ((extraList k).map (fun m => m+100*x)).prod

theorem denEval_eq (k : Profile) (x : ℤ) : denEval k x = (denominator k).eval x := by
  have hn : nodeList.Nodup ∧ nodeList.toFinset = finiteNodes := by decide +kernel
  have he : (extraList k).Nodup ∧ (extraList k).toFinset = extras k := by
    cases k <;> decide +kernel
  simp only [denEval,denominator,eval_mul,eval_list_prod,List.map_map,Function.comp_def,eval_pow,eval_add,eval_one,eval_C,eval_X,
    ← hn.2,← he.2,List.prod_toFinset _ hn.1,List.prod_toFinset _ he.1]

private theorem read_digit (r : ℤ) (hr : 0 < r) (n : ℕ) (d : ℕ → ℤ)
    (h : ∀ j < n, 0 ≤ d j ∧ d j < r) (i : ℕ) (hi : i < n) :
    ((∑ j ∈ Finset.range n, d j * r^j) / r^i) % r = d i := by
  induction n generalizing d i with
  | zero => omega
  | succ n ih =>
    have he : ∑ j ∈ Finset.range (n+1), d j * r^j =
        d 0 + (∑ j ∈ Finset.range n, d (j+1) * r^j) * r := by
      rw [Finset.sum_range_succ',Finset.sum_mul,pow_zero,mul_one,add_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [pow_succ,mul_assoc]
    obtain ⟨hl,hu⟩ := h 0 (Nat.succ_pos _)
    rw [he]
    cases i with
    | zero => rw [pow_zero,Int.ediv_one,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hl hu]
    | succ i =>
      rw [pow_succ',← Int.ediv_ediv_of_nonneg hr.le,Int.add_mul_ediv_right _ _ hr.ne',
        Int.ediv_eq_zero_of_lt hl hu,zero_add]
      exact ih (fun j => d (j+1)) (fun j hj => h (j+1) (by omega)) i (by omega)

def denCoeff (k : Profile) (i : ℕ) : ℤ := (denEval k (2^512) / (2^512)^i) % 2^512

theorem denCoeff_eq (k : Profile) (i : ℕ) (hi : i ≤ degreeBound k) :
    denCoeff k i = (denominator k).coeff i := by
  have hb : denEval k 1 < 2^512 := by cases k <;> decide +kernel
  rw [denEval_eq,eval_eq_sum_range,denominator_degree] at hb
  simp only [one_pow,mul_one] at hb
  rw [denCoeff,denEval_eq,eval_eq_sum_range,denominator_degree]
  refine read_digit _ (by positivity) _ _ ?_ _ (Nat.lt_succ_of_le hi)
  intro j hj
  exact ⟨(denominator_coeff_pos k (Nat.le_of_lt_succ hj)).le,
    lt_of_le_of_lt (Finset.single_le_sum (f := (denominator k).coeff)
      (fun l hl => (denominator_coeff_pos k (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).le)
      (Finset.mem_range.mpr hj)) hb⟩

/-- Coefficients of the quotient upon exact division by n + X. -/
def divLinear (n : ℤ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => a 0 / n
  | i+1 => (a (i+1) - divLinear n a i) / n

private theorem divLinear_eq {n : ℤ} {a : ℕ → ℤ} {P Q : ℤ[X]} {d : ℕ}
    (hn : n ≠ 0) (he : P = Q * (Polynomial.C n + X))
    (ha : ∀ i ≤ d, a i = P.coeff i) (i : ℕ) (hi : i ≤ d) :
    divLinear n a i = Q.coeff i := by
  induction i with
  | zero =>
    rw [divLinear,ha _ hi,he,mul_add,coeff_add,coeff_mul_C,coeff_mul_X_zero,add_zero,
      Int.mul_ediv_cancel _ hn]
  | succ i ih =>
    rw [divLinear,ha _ hi,he,mul_add,coeff_add,coeff_mul_C,coeff_mul_X,ih (by omega),
      add_sub_cancel_right,Int.mul_ediv_cancel _ hn]

def shiftedDen (k : Profile) : ℕ → ℤ
  | 0 => denCoeff k 0
  | i+1 => denCoeff k (i+1) + denCoeff k i

theorem shiftedDen_eq (k : Profile) (i : ℕ) (hi : i ≤ degreeBound k) :
    shiftedDen k i = (denominator k * (1+X)).coeff i := by
  rw [mul_add,mul_one,coeff_add]
  cases i with
  | zero => rw [shiftedDen,coeff_mul_X_zero,add_zero,denCoeff_eq k _ hi]
  | succ i => rw [shiftedDen,denCoeff_eq k _ hi,denCoeff_eq k _ (by omega),coeff_mul_X]

def valueCoeff (k : Profile) (n : ℤ) := divLinear n (shiftedDen k)
def slopeCoeff (k : Profile) (n : ℤ) := divLinear n (valueCoeff k n)

variable {k : Profile} {n : ℤ} {i j : ℕ}

theorem valueCoeff_eq (hn : n ∈ finiteNodes) (hi : i ≤ degreeBound k) :
    valueCoeff k n i = (Rows.valuePoly k n).coeff i :=
  divLinear_eq ((mem_finiteNodes n).mp hn).1.1.ne' (Rows.canonical_polys k hn).1
    (shiftedDen_eq k) _ hi

theorem slopeCoeff_eq (hn : n ∈ finiteNodes) (hi : i ≤ degreeBound k) :
    slopeCoeff k n i = (Rows.slopePoly k n).coeff i :=
  divLinear_eq ((mem_finiteNodes n).mp hn).1.1.ne' (Rows.canonical_polys k hn).2
    (fun _ h => valueCoeff_eq hn h) _ hi

def powerCoeff (k : Profile) : ℕ → ℕ → ℤ
  | 0 => denCoeff k
  | j+1 => divLinear 1 (powerCoeff k j)

theorem powerCoeff_eq (hj : j ≤ 3) (hi : i ≤ degreeBound k) :
    powerCoeff k j i = (denominator k /ₘ (1+X)^j).coeff i := by
  induction j generalizing i with
  | zero => rw [powerCoeff,pow_zero,divByMonic_one,denCoeff_eq k i hi]
  | succ j ih =>
    have hm : (1+X : ℤ[X]).Monic := by rw [add_comm]; simpa using monic_X_add_C (1:ℤ)
    obtain ⟨P,hP⟩ := cubic_divisions k hj
    have he : denominator k /ₘ (1+X)^j =
        (denominator k /ₘ (1+X)^(j+1)) * (Polynomial.C 1 + X) := by
      rw [hP,mul_divByMonic_cancel_left _ (hm.pow (j+1)),pow_succ,mul_assoc,
        mul_divByMonic_cancel_left _ (hm.pow j),map_one,mul_comm]
    exact divLinear_eq (by norm_num : (1:ℤ) ≠ 0) he (fun _ h => ih (by omega) h) i hi

def cubicCoeff (k : Profile) (j i : ℕ) : ℤ :=
  if j ≤ i then powerCoeff k j (i-j) else 0

theorem cubicCoeff_eq (hj : j ≤ 3) (hi : i ≤ degreeBound k) :
    cubicCoeff k j i = (Rows.cubicPoly k j).coeff i := by
  rw [cubicCoeff,Rows.cubicPoly,coeff_X_pow_mul',powerCoeff_eq hj (by omega)]

def rowB (k : Profile) (a : ℕ → ℤ) (i : ℕ) := RB.ofFrac (a i) (denCoeff k i).toNat

theorem rowB_mem {a : ℕ → ℤ} {P : ℤ[X]} (he : a i = P.coeff i) (hi : i ≤ degreeBound k) :
    (rowB k a i).Mem (row k P i) := by
  have hp := denominator_coeff_pos k hi
  rw [rowB,he,denCoeff_eq k i hi]
  have h := RB.mem_ofFrac (P.coeff i) (q := ((denominator k).coeff i).toNat) (by omega)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hp.le] at h
  exact h

def valueB (k : Profile) (n : ℤ) := rowB k (valueCoeff k n)
def slopeB (k : Profile) (n : ℤ) := rowB k (slopeCoeff k n)
def cubicB (k : Profile) (j : ℕ) := rowB k (cubicCoeff k j)

theorem valueB_mem (hn : n ∈ finiteNodes) (hi : i ≤ degreeBound k) :
    (valueB k n i).Mem (row k (Rows.valuePoly k n) i) :=
  rowB_mem (valueCoeff_eq hn hi) hi

theorem slopeB_mem (hn : n ∈ finiteNodes) (hi : i ≤ degreeBound k) :
    (slopeB k n i).Mem (row k (Rows.slopePoly k n) i) :=
  rowB_mem (slopeCoeff_eq hn hi) hi

theorem cubicB_mem (hj : j ≤ 3) (hi : i ≤ degreeBound k) :
    (cubicB k j i).Mem (row k (Rows.cubicPoly k j) i) :=
  rowB_mem (cubicCoeff_eq hj hi) hi

end Compact
end
end TriangularVortexLattices.ExactCertificates
