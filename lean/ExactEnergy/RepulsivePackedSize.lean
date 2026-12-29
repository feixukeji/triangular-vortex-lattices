import ExactEnergy.RepulsiveCandidate
import ExactEnergy.RepulsivePack

/-!
# Soundness of the packed solve

The midpoint vector is multiplied by the stored trial inverse exactly.
The input radii are handled once by the operator bound, together with
the residual error. Thus the output needs only one common radius.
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
namespace Packing

set_option maxHeartbeats 900000
set_option maxRecDepth 4800

variable {plus : Bool} {Y : ℕ → RB} {y : Coeff FinIndex} {B : Compact.FreeBoxes} {b : Free}

noncomputable def midpoint (Y : ℕ → RB) : Coeff FinIndex :=
  ⟨fun i => ((Y (serial i)).mid:ℝ)/2^128,Memℓp.all _⟩

def radius (Y : ℕ → RB) := sumNat (fun i => (Y i).rad) 74

def output (plus : Bool) (Y : ℕ → RB) (i : ℕ) :=
  RB.ofFrac (digit (product plus Y) i) ((10^20)*(2^128))

theorem midpoint_mem (Y : ℕ → RB) : Contains Y (midpoint Y) := by
  intro j
  change |(↑(Y (serial j)).mid:ℝ)/2^128 * 2^128 - (Y (serial j)).mid| ≤ ((Y (serial j)).rad:ℝ)
  rw [div_mul_cancel₀ _ (by norm_num),sub_self,abs_zero]
  positivity

theorem midpoint_err (hy : Contains Y y) :
    ‖y - midpoint Y‖ * 2^128 ≤ (radius Y:ℝ) := by
  rw [radius,sumNat_eq,← sum_serial,coeff_finite_norm,Finset.sum_mul,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  change |y i - ((Y (serial i)).mid : ℝ)/2^128| * 2^128 ≤ ((Y (serial i)).rad : ℝ)
  rw [← abs_of_pos (show 0 < (2:ℝ)^128 by norm_num), ← abs_mul]
  rw [abs_of_pos (show 0 < (2:ℝ)^128 by norm_num),sub_mul,div_mul_cancel₀ _ (by norm_num)]
  exact hy i

theorem small_midpoint (h : total Y ≤ 40*2^128) (i : ℕ) (hi : i < 74) :
    |(Y i).mid| ≤ 2^140 := by
  rw [total,sumNat_eq] at h
  have he := (Finset.single_le_sum (f := fun i => (Y i).absHi)
    (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans h
  unfold RB.absHi at he
  rw [abs_le]
  omega

theorem output_mem (plus : Bool) (h : total Y ≤ 40*2^128) :
    Contains (output plus Y) (trialSolve plus (midpoint Y)) := by
  intro i
  have he := product_digit plus Y (small_midpoint h) _ (serial i).isLt
  rw [output,he]
  have hv := RB.mem_ofFrac (dot plus Y (serial i)) (q := 10^20*2^128) (by positivity)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hv
  have hd : trialSolve plus (midpoint Y) i = (dot plus Y (serial i):ℝ)/(10^20*2^128) := by
    rw [trialSolve,matrix_apply,dot,← sum_serial,Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [trial,Interpolation.center,lp.coeFn_neg,Pi.neg_apply,scale,Int.cast_pow,Int.cast_ofNat,
      Int.cast_mul,Int.cast_neg]
    change (val (cols plus) (serial j) (serial i):ℝ)/10^20 *
      (-(((Y (serial j)).mid:ℝ)/2^128)) = _
    ring
  rw [hd]
  exact hv

def check (plus : Bool) (B : Compact.FreeBoxes) (Y : ℕ → RB) : Bool :=
  let X := output plus Y
  decide (total Y ≤ 40 * 2^128) && decide (total X ≤ 30 * 2^128) &&
    decide (freeTotal B ≤ 450 * 2^128) && decide (remote X * (2*10^9) ≤ 2^128) &&
    decide (radius Y * 10^12 ≤ 2^128)

def boxes (plus : Bool) (Y : ℕ → RB) (i : ℕ) :=
  (output plus Y i).widen (2^128/(2*10^9)+1)

def solve (plus : Bool) (B : Compact.FreeBoxes) (Y : ℕ → RB) : Candidate :=
  ⟨B,boxes plus Y,check plus B Y⟩

theorem solve_valid (I : FiniteInverse σ) (h : CloseMatrix σ plus)
    (hb : B.Mem b) (hy : Contains Y y) (hc : (solve plus B Y).check) :
    (solve plus B Y).Valid b (I.V (-y)) := by
  simp only [solve,check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hy',hx⟩,hb'⟩,hr⟩,hd⟩ := hc
  have hp := output_mem plus hy'
  have hy₀ := to_real_limit' (midpoint_mem Y).total hy'
  have hx₀ := to_real_limit' hp.total hx
  have hb₀ := to_real_limit' (free_total hb) hb'
  have hr₀ := to_real_limit hp.remote (by decide : 0 < 2*10^9)
    (m := 1) (by rw [one_mul]; exact hr)
  have hd₀ := to_real_limit (midpoint_err hy) (by decide : 0 < 10^12)
    (m := 1) (by rw [one_mul]; exact hd)
  push_cast at hy₀ hx₀ hb₀ hr₀ hd₀
  let w := midpoint Y
  let x := trialSolve plus w
  have he : ‖I.V (-y) - x‖ ≤ 1/(2*10^9) := by
    have hu : ‖I.V (-y) - I.V (-w)‖ ≤ 20 * ‖y-w‖ := by
      rw [← map_sub,neg_sub_neg,norm_sub_rev y w]
      exact I.V.le_of_opNorm_le I.bound _
    have he' := norm_sub_le_norm_sub_add_norm_sub (I.V (-y)) (I.V (-w)) x
    linarith only [he',hu,trial_error I h w,hy₀,hx₀,hd₀]
  refine ⟨hb,?_,?_⟩
  · intro i
    refine RB.mem_widen _ (hp i) ?_
    have hi : |I.V (-y) i - x i| ≤ ‖I.V (-y)-x‖ := by
      rw [coeff_finite_norm]
      exact Finset.single_le_sum (f := fun j => |(I.V (-y)-x) j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_right (hi.trans he) (by positivity)).trans (by norm_num)
  · constructor
    · linarith only [hb₀,hx₀,he,norm_sub_norm_le (I.V (-y)) x]
    · linarith only [remote_le (I.V (-y)) x,hr₀,he]

end Packing

end Rows
end Vortex.Repulsive
end
