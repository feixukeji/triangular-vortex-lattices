import ExactEnergy.RepulsiveDataJet

/-!
# The four free columns at every finite interpolation node

The direct background and both nonperiodic origin columns have exact
zero jets at all positive nodes. The periodic origin column retains
its aliases. Only the transformed pole columns require quadrature.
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

open Compact Pole

namespace DataJet

set_option maxRecDepth 4800
set_option maxHeartbeats 1000000

def zero : DataJet := ⟨RB.zero,RB.zero⟩

def background (S T : RB) : DataJet :=
  zero.add ((fromDerivatives fun j => backgroundB true j T).scale S)

def periodic (S T : RB) : DataJet :=
  (fromDerivatives fun j => periodicDirectB .double 0 j T).add
    ((fromDerivatives fun j => periodicB .double 0 j T).scale S)

def pole (s : Pole.Order) (S T : RB) : DataJet :=
  zero.add ((fromDerivatives fun j => bandAtB true s 0 T j).scale S)

def freeWave (B : FreeBoxes) (S T : RB) : DataJet :=
  ((((background S T).scale B.background).add ((periodic S T).scale B.periodic)).add
    ((pole .double S T).scale B.doublePole)).add ((pole .simple S T).scale B.simplePole)

variable {T S : RB} {n : ↥finiteNodes}

lemma zero_mem {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hv : f t = 0) (hd : deriv f t = 0) :
    zero.Mem f t :=
  ⟨by rw [hv]; exact RB.mem_zero,by rw [hd]; exact RB.mem_zero,hf.differentiable (by simp) _⟩

lemma background_mem (hs : S.Mem σ) (ht : T.Mem (n:ℝ)) :
    (background S T).Mem (signed σ periodicProduct backgroundDual) (n:ℝ) := by
  obtain ⟨hv,hd,_⟩ := periodicProduct_jets (finite_node n).2
  have hh : ContDiff ℝ 1 periodicProduct := by
    rw [← background_direct]
    exact backgroundBand.spectrum.normalized.smooth _
  exact (zero_mem hh hv hd).add
    ((fromDerivatives_mem (background_smooth 1) (fun j => backgroundB_mem true j ht)).scale hs)

lemma periodic_mem (hs : S.Mem σ) (ht : T.Mem t) :
    (periodic S T).Mem (signed σ (periodicDirect .double 0) (periodicDual .double 0)) t :=
  (fromDerivatives_mem (periodic_smooth .double 0 1).1
    (fun j => periodicDirect_mem .double 0 j ht)).add
    ((fromDerivatives_mem (periodic_smooth .double 0 1).2
      (fun j => Bounds.periodic_mem .double 0 j ht)).scale hs)

lemma pole_mem (s : Pole.Order) (hs : S.Mem σ) (ht : T.Mem (n:ℝ)) :
    (pole s S T).Mem (signed σ (poleColumn s 0) (poleDual s 0)) (n:ℝ) := by
  have h := finite_node n
  have h₀ : 0 ≤ (n:ℝ) := by exact_mod_cast h.1.le
  have h₁ : (n:ℝ) ≤ 85 := by exact_mod_cast (finite_bound n).2
  obtain ⟨hv,hd⟩ := off_center s (n := 0) (by decide) h.2 h.1.ne'
  have hd' : ContDiff ℝ 1 (poleDual s 0) := (poleBand s 0).spectrum.dual.normalized.smooth _
  exact (zero_mem (poleColumn_smooth _ _ _) hv hd).add
    ((fromDerivatives_mem hd' (fun j =>
      bandAt_mem true s j ht (n := 0) le_rfl (by decide) h₀ h₁)).scale hs)

theorem freeWave_mem {B : FreeBoxes} {b : Free} (hb : B.Mem b) (hs : S.Mem σ)
    (ht : T.Mem (n:ℝ)) : (freeWave B S T).Mem (b.wave σ) (n:ℝ) :=
  ((((background_mem hs ht).scale hb.1).add ((periodic_mem hs ht).scale hb.2.1)).add
    ((pole_mem .double hs ht).scale hb.2.2.1)).add ((pole_mem .simple hs ht).scale hb.2.2.2)

end DataJet

end Rows
end Vortex.Repulsive
end
