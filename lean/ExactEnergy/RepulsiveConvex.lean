import ExactEnergy.RepulsiveSource

/-!
# Convexity of the finite coefficient inequalities

The two size bounds and the bracket test pass from each coefficient
column individually to its average, including after recombination.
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

variable {k : Profile} {f : ℕ → Free} {v : ℕ → Coeff FinIndex}

lemma average_upper (k : Profile) (hz : 0 < z) (F : ℕ → ℝ)
    {M : ℝ} (h : ∀ i ≤ degreeBound k, F i ≤ M) : average k z F ≤ M := by
  rw [← average_const k hz.le M]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact mul_le_mul_of_nonneg_left (h i hi') (basisWeight_nonneg k hz.le hi')

lemma average_abs (k : Profile) (hz : 0 < z) (F : ℕ → ℝ) :
    |average k z F| ≤ average k z (fun i => |F i|) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (basisWeight_nonneg k hz.le
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))]

lemma meanFree_mass (k : Profile) (hz : 0 < z) (f : ℕ → Free) :
    (meanFree k z f).mass ≤ average k z (fun i => (f i).mass) := by
  simp only [Free.mass,meanFree,average_add]
  exact add_le_add (add_le_add (add_le_add (average_abs k hz _) (average_abs k hz _))
    (average_abs k hz _)) (average_abs k hz _)

lemma meanCoeff_norm (k : Profile) (hz : 0 < z) (v : ℕ → Coeff FinIndex) :
    ‖meanCoeff k z v‖ ≤ average k z (fun i => ‖v i‖) := by
  simp_rw [coeff_finite_norm,meanCoeff_apply,average_sum]
  exact Finset.sum_le_sum fun j _ => average_abs k hz _

lemma meanCoeff_remote (k : Profile) (hz : 0 < z) (v : ℕ → Coeff FinIndex) :
    remoteMass (meanCoeff k z v) ≤ average k z (fun i => remoteMass (v i)) := by
  simp_rw [remoteMass,meanCoeff_apply,average_sum,average_right]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (average_abs k hz _)
    (by unfold beyond; split <;> norm_num)

theorem mean_size (hz : 0 < z) (h : ∀ i ≤ degreeBound k, SizeBounds (f i) (v i)) :
    SizeBounds (meanFree k z f) (meanCoeff k z v) := by
  constructor
  · apply (add_le_add (meanFree_mass k hz f) (meanCoeff_norm k hz v)).trans
    rw [← average_add]
    exact average_upper k hz _ (fun i hi => (h i hi).mass)
  · exact (meanCoeff_remote k hz v).trans (average_upper k hz _ (fun i hi => (h i hi).remote))

lemma mean_bracket (k : Profile) (z t : ℝ) (f : ℕ → Free) (v : ℕ → Coeff FinIndex) :
    (Bracket.ofCoefficients (meanFree k z f) (meanCoeff k z v)).value t =
      average k z (fun i => (Bracket.ofCoefficients (f i) (v i)).value t) := by
  simp only [Bracket.value,Far.bracket,average_add,average_sum,average_div]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : n ∈ finiteNodes <;>
    simp only [Bracket.ofCoefficients,meanFree,h,dite_true,dite_false,meanCoeff_apply]

def signedBracket (I : FiniteInverse σ) (k : Profile) (d a : ℝ) (i : ℕ) :=
  Bracket.ofCoefficients (free k d σ i) (x I k d a i)

def totalBracket (I : FiniteInverse σ) (k : Profile) (d a z : ℝ) :=
  finiteBracket I (source k d a z) (meanFree k z (free k d σ))

theorem totalBracket_value (I : FiniteInverse σ) (k : Profile) (d a t : ℝ) (hz : 0 < z) :
    (totalBracket I k d a z).value t =
      average k z (fun i => (signedBracket I k d a i).value t) := by
  rw [totalBracket,finiteBracket,finiteSolution_eq I k d a hz]
  exact mean_bracket _ _ _ _ _

theorem positive (I : FiniteInverse σ) (k : Profile) (d a : ℝ) (hz : 0 < z)
    (h : ∀ i ≤ degreeBound k, (signedBracket I k d a i).Positive) :
    (totalBracket I k d a z).Positive := by
  intro t ht
  rw [totalBracket_value I k d a t hz]
  exact basisWeight_lower k hz.le _ (fun i hi => h i hi t ht)

theorem positive_half (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1) (k : Profile)
    (d a σ : ℝ) (hz : 0 < z)
    (h : ∀ i ≤ degreeBound k,
      (Bracket.half σ (signedBracket Im k d a i) (signedBracket Ip k d a i)).Positive) :
    (Bracket.half σ (totalBracket Im k d a z) (totalBracket Ip k d a z)).Positive := by
  intro t ht
  have he := basisWeight_lower k hz.le
    (fun i => (Bracket.half σ (signedBracket Im k d a i) (signedBracket Ip k d a i)).value t)
    (fun i hi => h i hi t ht)
  change _ ≤ average k z _ at he
  simp only [Bracket.value_half,half,average_smul,average_add,
    totalBracket_value Im k d a t hz,totalBracket_value Ip k d a t hz] at he ⊢
  exact he

def VectorTest (I : FiniteInverse σ) (k : Profile) (d a : ℝ) : Prop :=
  ∀ i ≤ degreeBound k, SizeBounds (free k d σ i) (x I k d a i)

theorem VectorTest.bounds {I : FiniteInverse σ} (h : VectorTest I k d a) (hz : 0 < z) :
    SizeBounds (meanFree k z (free k d σ))
      (finiteSolution I (source k d a z) (meanFree k z (free k d σ))) := by
  rw [finiteSolution_eq I k d a hz]
  exact mean_size hz h

end Rows
end Vortex.Repulsive
end
