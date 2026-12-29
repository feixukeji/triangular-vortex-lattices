import ExactEnergy.RepulsiveDataFree
import ExactCertificates.TaylorEndpoints

/-!
# The right-hand sides of all ten finite problems

Each entry uses the two exact rational rows for that node. The remaining
endpoint jets are supported at the first node.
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

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def rhsB (k : Profile) (D A S : RB) (i m : ℕ) :=
  let n := listedNode m
  let T := RB.ofInt n
  let F := (DataJet.targetBase k D A T i).add (DataJet.freeWave (freeB k D S i) S T)
  let R := DataJet.targetR k D A T
  let v := valueB k n i
  let w := slopeB k n i
  jetB n (F.v.add (R.v.mul v)) (F.slope.add ((R.slope.mul v).sub (R.v.mul w))) (listedSlope m)

variable {D A S U : RB} {k : Profile} {u : ℝ}

theorem rhsB_mem (hd : 1 ≤ d) (hD : D.Mem d) (ha : A.Mem a) (hs : S.Mem σ)
    {i : ℕ} (hi : i ≤ degreeBound k) : Contains (rhsB k D A S i) (rhs k d a σ i) := by
  intro j
  have ht := RB.mem_ofInt j.1.val
  have hv := valueB_mem j.1.property hi
  have hw := slopeB_mem j.1.property hi
  have hF := (DataJet.targetBase_mem hD ha ht hi).add
    (DataJet.freeWave_mem (n := j.1) (freeB_mem hd hD hs hi) hs ht)
  have hR := DataJet.targetR_mem k hD ha ht
  rw [rhsB,← (serial_correct j).1,← (serial_correct j).2]
  exact jet_mem (finite_node j.1).2 (RB.mem_add hF.val (RB.mem_mul hR.val hv))
    (RB.mem_add hF.der (RB.mem_sub (RB.mem_mul hR.der hv) (RB.mem_mul hR.val hw))) _

def envelopeJet (U : RB) (n : ℤ) : DataJet :=
  if n = 1 then ⟨(qB 1).mul U,(qB 1).neg⟩ else DataJet.zero

theorem envelopeJet_mem (hu : U.Mem u) {n : ℤ} (hn : n ∈ nodes) :
    (envelopeJet U n).Mem (envelope u) n := by
  obtain ⟨hv,hd,hr⟩ := envelope_jets u
  have he := (envelope_nodes u).diff hn
  by_cases h : n = 1
  · subst n
    have hq : (qB 1).Mem (nodeQ 1) := q_mem (n := 1) (by decide)
    rw [envelopeJet,ite_eq_left rfl]
    refine ⟨?_,?_,he⟩
    · rw [Int.cast_one,hv]; exact RB.mem_mul hq hu
    · rw [Int.cast_one,hd]; exact RB.mem_neg hq
  · obtain ⟨hv',hd'⟩ := hr n hn ((node_cases hn).resolve_left h)
    rw [envelopeJet,ite_eq_right h]
    exact ⟨by rw [hv']; exact RB.mem_zero,by rw [hd']; exact RB.mem_zero,he⟩

def endpointRhs (U : RB) (B : FreeBoxes) (S : RB) (m : ℕ) :=
  let n := listedNode m
  let F := (envelopeJet U n).add (DataJet.freeWave B S (RB.ofInt n))
  jetB n F.v F.slope (listedSlope m)

theorem endpointRhs_mem (hu : U.Mem u) {B : FreeBoxes} {b : Free} (hb : B.Mem b)
    (hs : S.Mem σ) :
    Contains (endpointRhs U B S) (finiteRows (envelope u + b.wave σ)) := by
  intro j
  have hF := (envelopeJet_mem hu (finite_node j.1)).add
    (DataJet.freeWave_mem (n := j.1) hb hs (RB.mem_ofInt j.1.val))
  rw [endpointRhs,← (serial_correct j).1,← (serial_correct j).2]
  exact jet_mem (finite_node j.1).2 hF.val hF.der _

end Rows
end Vortex.Repulsive
end
