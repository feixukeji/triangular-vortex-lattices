import ExactEnergy.RepulsiveFamilies
import ExactCertificates.TaylorRows
import ExactCertificates.Indexing

/-!
# A posteriori bound for the actual solution

The residual of the existing rational inverse table is controlled in
column-sum norm. We multiply the error in the interpolation matrix by
the norm of the computed vector. Counting this error once for the whole
vector avoids a loss of 24 in the bound on remote pole coefficients.
-/

section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive
namespace Rows
open Elimination SQC Bounds

variable {z σ d a t : ℝ}

open BlockData

variable {plus : Bool}

def CloseMatrix (σ : ℝ) (plus : Bool) : Prop := ∀ i j,
  |entry σ i j - Interpolation.center (centralRows plus) i j| ≤ 1/10^14

noncomputable def trialSolve (plus : Bool) (y : Coeff FinIndex) :=
  matrix (trial (cols plus)) (-y)

theorem trial_error (I : FiniteInverse σ) (h : CloseMatrix σ plus) (y : Coeff FinIndex) :
    ‖I.V (-y) - trialSolve plus y‖ ≤
      20 * (1/10^18 * ‖y‖ + 74/10^14 * ‖trialSolve plus y‖) := by
  let A := matrix (Interpolation.center (centralRows plus))
  let P := matrix (trial (cols plus))
  let x := trialSolve plus y
  have he : ‖1 - A.comp P‖ ≤ 1/10^18 := by
    rw [matrix_residual]
    exact matrix_norm _ (by norm_num) (product_bound plus)
  have ha : ‖M σ - A‖ ≤ 74/10^14 := by
    unfold A M
    rw [matrix_sub]
    apply matrix_norm _ (by norm_num)
    intro j
    refine (Finset.sum_le_sum (fun i _ => h i j)).trans ?_
    norm_num [finiteNodes_check.1]
  have h₁ : ‖-y - A x‖ ≤ 1/10^18 * ‖y‖ := by
    have hb := (1 - A.comp P).le_of_opNorm_le he (-y)
    rw [norm_neg] at hb
    exact hb
  have h₂ : ‖M σ x - A x‖ ≤ 74/10^14 * ‖x‖ := (M σ - A).le_of_opNorm_le ha x
  have h₃ : ‖-y - M σ x‖ ≤ 1/10^18 * ‖y‖ + 74/10^14 * ‖x‖ := by
    rw [show -y - M σ x = (-y - A x) - (M σ x - A x) by abel]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  have hb := I.V.le_of_opNorm_le I.bound (-y - M σ x)
  rw [map_sub,I.left] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left h₃ (by norm_num))

def trialBox (plus : Bool) (j i : ℕ) := RB.ofFrac (val (cols plus) j i) (10^20)

def predict (plus : Bool) (Y : ℕ → RB) (i : ℕ) :=
  (sumRB (fun j => (trialBox plus j i).mul (Y j)) 74).neg

def Contains (Y : ℕ → RB) (y : Coeff FinIndex) := ∀ j, (Y (serial j)).Mem (y j)

variable {Y : ℕ → RB} {y : Coeff FinIndex}

theorem scaled_mem (v : ℤ) : (RB.ofFrac v (10^20)).Mem (v / (scale:ℝ)) := by
  have h := RB.mem_ofFrac v (q := 10^20) (by positivity)
  have he : (scale:ℝ) = ((10^20:ℕ):ℝ) := by norm_num [scale]
  rw [he]
  exact h

set_option maxHeartbeats 800000 in
theorem Contains.predicts (hy : Contains Y y) (plus : Bool) :
    Contains (predict plus Y) (trialSolve plus y) := by
  intro i
  rw [trialSolve,map_neg,lp.coeFn_neg,Pi.neg_apply,matrix_apply]
  apply RB.mem_neg
  let g (n : ℕ) := if h : n < 74 then
    trial (cols plus) i (serial.symm ⟨n,h⟩) * y (serial.symm ⟨n,h⟩) else 0
  have hg (j : FinIndex) : g (serial j) = trial (cols plus) i j * y j := by
    simp [g]
  simp_rw [← hg]
  rw [sum_serial g]
  apply mem_sumRB
  intro n hn
  let j := serial.symm ⟨n,hn⟩
  have hj : serial j = ⟨n,hn⟩ := serial.apply_symm_apply _
  simp only [g,dite_eq_left hn]
  have hv := hy j
  rw [hj] at hv
  have hm : (trialBox plus n (serial i)).Mem (trial (cols plus) i j) := by
    rw [trial,Interpolation.center,hj]
    exact scaled_mem (val (cols plus) n (serial i))
  exact RB.mem_mul hm hv

def total (Y : ℕ → RB) := sumNat (fun i => (Y i).absHi) 74
def remote (Y : ℕ → RB) := sumNat (fun i => if 57 < listedNode i then (Y i).absHi else 0) 74

theorem Contains.total (hy : Contains Y y) : ‖y‖ * 2^128 ≤ (Rows.total Y:ℝ) := by
  rw [Rows.total,sumNat_eq,← sum_serial,coeff_finite_norm,Finset.sum_mul,Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => RB.abs_le_absHi (hy i))

theorem Contains.remote (hy : Contains Y y) : remoteMass y * 2^128 ≤ (Rows.remote Y:ℝ) := by
  rw [Rows.remote,sumNat_eq,← sum_serial,remoteMass,Finset.sum_mul,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : 57 < i.1.val
  · simpa only [← (serial_correct i).1,h,ite_true,beyond,mul_one] using
      RB.abs_le_absHi (hy i)
  · simp only [← (serial_correct i).1,h,ite_false,beyond,mul_zero,zero_mul,Nat.cast_zero,le_refl]

end Rows
end Vortex.Repulsive
end
