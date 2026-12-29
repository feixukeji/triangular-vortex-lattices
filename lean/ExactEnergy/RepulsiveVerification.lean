import ExactEnergy.RepulsiveValidate

/-!
# Boolean obligations for the energy inequalities

The two matrix enclosures and these ten explicit tests suffice. The
tests contain no quantification over functions or profile parameters.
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

open Compact
set_option maxRecDepth 4800
set_option maxHeartbeats 1000000

def smallCheck (n : ℤ) : Bool :=
  let D := RB.ofInt n
  bilateralCheck .upper D (upperB D) && bilateralCheck .lower D (lowerB D)

structure NumericalTests : Prop where
  minus : scalarCheck .minus
  plus : scalarCheck .plus
  three : smallCheck 3
  four : smallCheck 4
  seven : smallCheck 7
  left : endpointCheck RB.zero
  right : endpointCheck (RB.ofFrac 1 30)

variable (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
  (hm : CloseMatrix (-1) false) (hp : CloseMatrix 1 true)

include Im Ip hm hp

theorem smallCheck_sound {n : ℤ} (hn : 1 ≤ n) (hc : smallCheck n) : SmallRows Im Ip n := by
  simp only [smallCheck,Bool.and_eq_true] at hc
  have hd : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨bilateralCheck_sound Im Ip hm hp hd (RB.mem_ofInt n)
      (upperB_mem hd (RB.mem_ofInt n)) hc.1,
    bilateralCheck_sound Im Ip hm hp hd (RB.mem_ofInt n) (lowerB_mem hd (RB.mem_ofInt n)) hc.2⟩

theorem NumericalTests.sound (h : NumericalTests) : FiniteTests Im Ip := by
  have hu : (RB.ofFrac 1 30).Mem (1/30) := by simpa using RB.mem_ofFrac 1 (q := 30) (by decide)
  refine ⟨scalarCheck_sound Im hm h.minus,scalarCheck_sound Im hm h.plus,?_,?_,?_,
    endpointCheck_sound Im Ip hm hp RB.mem_zero h.left,endpointCheck_sound Im Ip hm hp hu h.right⟩
  · simpa only [Int.cast_ofNat] using smallCheck_sound Im Ip hm hp (by decide : (1:ℤ) ≤ 3) h.three
  · simpa only [Int.cast_ofNat] using smallCheck_sound Im Ip hm hp (by decide : (1:ℤ) ≤ 4) h.four
  · simpa only [Int.cast_ofNat] using smallCheck_sound Im Ip hm hp (by decide : (1:ℤ) ≤ 7) h.seven

omit Im Ip in
theorem NumericalTests.certificates (h : NumericalTests) :
    ∃ (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1), FiniteTests Im Ip := by
  obtain ⟨m⟩ := inverse_of_enclosure false
    (fun i j => (hm i j).trans (by norm_num : (1:ℝ)/10^14 ≤ 1/20000))
  obtain ⟨p⟩ := inverse_of_enclosure true
    (fun i j => (hp i j).trans (by norm_num : (1:ℝ)/10^14 ≤ 1/20000))
  exact ⟨m,p,h.sound m p hm hp⟩

end Rows
end Vortex.Repulsive
end
