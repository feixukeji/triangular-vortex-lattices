import ExactEnergy.RepulsiveCases
import ExactCertificates.TaylorTarget
import ExactCertificates.TaylorTests

/-!
# The exact finite parameter rows

The coefficient functions use monic polynomial division in ℤ[X] and the
decimal data of cone.json. Their averages give the value, first derivative,
free amplitudes and rational part used by the signed finite systems.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive
namespace Rows
open Elimination

variable {z σ d a t : ℝ}

lemma average_right (k : Profile) (z b : ℝ) (f : ℕ → ℝ) :
    average k z (fun i => f i * b) = average k z f * b := by
  simp only [average,Finset.sum_mul,mul_assoc]

lemma average_div (k : Profile) (z b : ℝ) (f : ℕ → ℝ) :
    average k z (fun i => f i / b) = average k z f / b := by
  simp only [div_eq_mul_inv,average_right]

lemma average_neg (k : Profile) (z : ℝ) (f : ℕ → ℝ) :
    average k z (fun i => -f i) = -average k z f := by
  simp only [average,mul_neg,Finset.sum_neg_distrib]

lemma average_sum {ι : Type*} (k : Profile) (z : ℝ) (s : Finset ι) (f : ℕ → ι → ℝ) :
    average k z (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, average k z (fun i => f i j) := by
  unfold average
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

lemma surjective_s {x : ℝ} (h : 0 < x) (h' : x < 1) : ∃ z, 0 < z ∧ s z = x := by
  have h₀ := sub_pos.mpr h'
  refine ⟨x / (1-x),by positivity,?_⟩
  unfold s
  field_simp
  ring

section Polynomial
open Polynomial

def valuePoly (k : Profile) (n : ℤ) := denominator k * (1+X) /ₘ (Polynomial.C n + X)
def slopePoly (k : Profile) (n : ℤ) := valuePoly k n /ₘ (Polynomial.C n + X)
def cubicPoly (k : Profile) (j : ℕ) := X^j * (denominator k /ₘ (1+X)^j)

lemma canonical_polys (k : Profile) {n : ℤ} (hn : n ∈ finiteNodes) :
    denominator k * (1+X) = valuePoly k n * (Polynomial.C n + X) ∧
    valuePoly k n = slopePoly k n * (Polynomial.C n + X) := by
  obtain ⟨P,Q,hP,hQ⟩ := node_divisions k hn
  have hm : (Polynomial.C n + X).Monic := by rw [add_comm]; exact monic_X_add_C _
  have hp : valuePoly k n = P := by rw [valuePoly,hP,mul_comm P,mul_divByMonic_cancel_left _ hm]
  have hq : slopePoly k n = Q := by rw [slopePoly,hp,hQ,mul_comm Q,mul_divByMonic_cancel_left _ hm]
  rwa [hp,hq,and_iff_left hQ]

lemma average_polys (k : Profile) {n : ℤ} (hn : n ∈ finiteNodes) (hz : 0 < z) :
    average k z (row k (valuePoly k n)) = (1+z)/(n+z) ∧
    average k z (row k (slopePoly k n)) = (1+z)/(n+z)^2 := by
  obtain ⟨hP,hQ⟩ := canonical_polys k hn
  have hm : (Polynomial.C n + X).Monic := by rw [add_comm]; exact monic_X_add_C _
  have hd : (Polynomial.C n + X).natDegree = 1 := by rw [add_comm,natDegree_X_add_C]
  have h₁ : (1+X : ℤ[X]).natDegree = 1 := by rw [add_comm]; simp
  have hne : (1+X : ℤ[X]) ≠ 0 := by intro he; simp [he] at h₁
  have hp : valuePoly k n ≠ 0 := by
    intro he
    rw [he,zero_mul] at hP
    exact mul_ne_zero (denominator_ne k) hne hP
  have hq : slopePoly k n ≠ 0 := by intro he; apply hp; rw [hQ,he,zero_mul]
  have hd₁ := congrArg natDegree hP
  have hd₂ := congrArg natDegree hQ
  rw [natDegree_mul (denominator_ne k) hne,denominator_degree,h₁,natDegree_mul hp hm.ne_zero,hd] at hd₁
  rw [natDegree_mul hq hm.ne_zero,hd] at hd₂
  have ht : 0 < (n:ℝ) := by exact_mod_cast ((mem_finiteNodes n).mp hn).1.1
  have hu := congrArg (aeval z) hP
  have hv := congrArg (aeval z) hQ
  simp only [map_mul,map_add,map_one,aeval_X,aeval_C,algebraMap_int_eq] at hu hv
  rw [average_row k hz.le _ (by omega),average_row k hz.le _ (by omega)]
  have hD := denominator_pos k hz.le
  constructor
  · rw [div_eq_div_iff hD.ne' (by positivity)]
    linear_combination -hu
  · rw [div_eq_div_iff hD.ne' (by positivity)]
    linear_combination -hu - ((n:ℝ)+z)*hv

theorem average_power (k : Profile) {j : ℕ} (hj : j ≤ 3) (hz : 0 < z) :
    average k z (row k (cubicPoly k j)) = s z ^ j := by
  obtain ⟨P,hP⟩ := cubic_divisions k hj
  have hm : (1+X : ℤ[X]).Monic := by rw [add_comm]; simpa using monic_X_add_C (1:ℤ)
  have hp : P ≠ 0 := by intro he; apply denominator_ne k; rw [hP,he,mul_zero]
  have hd := congrArg natDegree hP
  have h₁ : (1+X : ℤ[X]).natDegree = 1 := by rw [add_comm]; simp
  rw [denominator_degree,natDegree_mul (hm.pow j).ne_zero hp,natDegree_pow,h₁] at hd
  have hq : cubicPoly k j = X^j * P := by rw [cubicPoly,hP,mul_divByMonic_cancel_left _ (hm.pow j)]
  have hd' : (X^j*P).natDegree ≤ degreeBound k := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hp,natDegree_X_pow]
    omega
  rw [hq,average_row k hz.le _ hd',s,div_pow,
    div_eq_div_iff (denominator_pos k hz.le).ne' (by positivity),hP]
  simp only [map_mul,map_pow,map_add,map_one,aeval_X]
  ring

end Polynomial

def sRow (k : Profile) := row k (cubicPoly k 1)

def c (k : Profile) (i : ℕ) : ℝ :=
  match k with
  | .plus => -(73/400 + 17/250*sRow k i + 3/125*row k (cubicPoly k 2) i +
      3/250*row k (cubicPoly k 3) i)
  | .minus => 0
  | .upper => 1/4
  | .lower => 1/20

def table (k : Profile) := if k = .plus then plusTable else minusTable

def entryAt (k : Profile) (j i : ℕ) : ℝ :=
  (((((table k)[j]?).getD [])[i]?).getD 0 : ℤ) / (10:ℝ)^26

def ell (k : Profile) (i : ℕ) : ℝ := (laguerreNumerator (table k) i:ℝ)/10^26

def free (k : Profile) (d σ : ℝ) (i : ℕ) : Free :=
  match k with
  | .plus | .minus => scalarFree (entryAt k 0 i) (entryAt k 1 i) (entryAt k 2 i)
  | .upper => repulsiveFree σ 1
  | .lower => repulsiveFree σ (1-20*sRow k i/(21*sigma d))

def base (k : Profile) (d a : ℝ) (i : ℕ) := Compact.base d a (c k i) (ell k i)

def r (k : Profile) (d a t : ℝ) := Compact.numerator k t * (a * Real.exp (-sigma d*t))

lemma average_c (k : Profile) (hz : 0 < z) :
    average k z (c k) = match k with
    | .plus => -p (s z)
    | .minus => 0
    | .upper => 1/4
    | .lower => 1/20 := by
  cases k
  · unfold c sRow
    rw [average_neg,average_add,average_add,average_add,average_const _ hz.le,
      average_smul,average_smul,average_smul,average_power _ (by decide) hz,
      average_power _ (by decide) hz,average_power _ (by decide) hz,pow_one]
    rfl
  all_goals exact average_const _ hz.le _

lemma average_ell (k : Profile) (z : ℝ) : average k z (ell k) = laguerreAt k z := rfl

end Rows
end Vortex.Repulsive
end
