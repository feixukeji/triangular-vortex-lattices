import ExactEnergy.RepulsiveTrial

/-!
# The coefficient table and its norm tests

A single pass through the trial solution bounds the true vector in ℓ¹
and every coordinate by a fixed-point interval. The inverse and its
actual Fourier entries occur only in the correctness theorem.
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

variable {plus : Bool} {Y : ℕ → RB} {y : Coeff FinIndex} {B : Compact.FreeBoxes} {b : Free}

def freeTotal (B : Compact.FreeBoxes) :=
  B.background.absHi + B.periodic.absHi + B.doublePole.absHi + B.simplePole.absHi

lemma free_total (h : B.Mem b) : b.mass * 2^128 ≤ (freeTotal B : ℝ) := by
  simp only [Free.mass,freeTotal,Nat.cast_add,add_mul]
  exact add_le_add (add_le_add (add_le_add (RB.abs_le_absHi h.1) (RB.abs_le_absHi h.2.1))
    (RB.abs_le_absHi h.2.2.1)) (RB.abs_le_absHi h.2.2.2)

def checkSize (plus : Bool) (B : Compact.FreeBoxes) (Y : ℕ → RB) : Bool :=
  let X := predict plus Y
  decide (total Y ≤ 40 * 2^128) && decide (total X ≤ 30 * 2^128) &&
    decide (freeTotal B ≤ 450 * 2^128) && decide (remote X * (2*10^9) ≤ 2^128)

def enclose (plus : Bool) (Y : ℕ → RB) (i : ℕ) :=
  (predict plus Y i).widen (2^128/(2*10^9)+1)

lemma remote_le (x w : Coeff FinIndex) : remoteMass x ≤ remoteMass w + ‖x-w‖ := by
  rw [remoteMass,remoteMass,coeff_finite_norm,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [lp.coeFn_sub,Pi.sub_apply]
  by_cases h : 57 < i.1.val
  · rw [beyond,ite_eq_left h,mul_one,mul_one]
    calc
      |x i| = |w i + (x i-w i)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  · simp only [beyond,h,ite_false,mul_zero,zero_add]
    exact abs_nonneg _

lemma to_real_limit {X m u : ℕ} {x : ℝ} (h : x*2^128 ≤ (X:ℝ)) (hu : 0 < u)
    (hX : X*u ≤ m*2^128) : x ≤ (m:ℝ)/u := by
  have he : (X:ℝ)*u ≤ (m:ℝ)*2^128 := by exact_mod_cast hX
  rw [le_div_iff₀ (by positivity : (0:ℝ) < u),← mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < 2^128),
    mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans he

lemma to_real_limit' {X m : ℕ} {x : ℝ} (h : x*2^128 ≤ (X:ℝ))
    (hX : X ≤ m*2^128) : x ≤ (m:ℝ) := by
  exact (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < 2^128)).mp
    (h.trans (by exact_mod_cast hX))

theorem size_sound (I : FiniteInverse σ) (h : CloseMatrix σ plus)
    (hb : B.Mem b) (hy : Contains Y y) (hc : checkSize plus B Y) :
    SizeBounds b (I.V (-y)) ∧ Contains (enclose plus Y) (I.V (-y)) := by
  simp only [checkSize,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hy',hx⟩,hb'⟩,hr⟩ := hc
  have hp := hy.predicts plus
  have hy₀ := to_real_limit' hy.total hy'
  have hx₀ := to_real_limit' hp.total hx
  have hb₀ := to_real_limit' (free_total hb) hb'
  have hr₀ := to_real_limit hp.remote (by decide : 0 < 2*10^9)
    (m := 1) (by rw [one_mul]; exact hr)
  push_cast at hy₀ hx₀ hb₀ hr₀
  have he : ‖I.V (-y) - trialSolve plus y‖ ≤ 1/(2*10^9) := by
    linarith only [trial_error I h y,hy₀,hx₀]
  constructor
  · constructor
    · linarith only [hb₀,hx₀,he,norm_sub_norm_le (I.V (-y)) (trialSolve plus y)]
    · linarith only [remote_le (I.V (-y)) (trialSolve plus y),hr₀,he]
  · intro i
    refine RB.mem_widen _ (hp i) ?_
    have hi : |I.V (-y) i - trialSolve plus y i| ≤ ‖I.V (-y)-trialSolve plus y‖ := by
      rw [coeff_finite_norm]
      exact Finset.single_le_sum (f := fun j => |(I.V (-y)-trialSolve plus y) j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_right (hi.trans he) (by positivity)).trans (by norm_num)

end Rows
end Vortex.Repulsive
end
