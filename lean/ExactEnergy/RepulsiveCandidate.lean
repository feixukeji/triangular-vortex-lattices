import ExactEnergy.RepulsiveRHS

/-!
# Computing the two signed solution tables

Cached entries can be used in all subsequent checks. No external
approximations of the right-hand side or solution are needed.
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

def cache {α : Type} [Inhabited α] (n : ℕ) (f : ℕ → α) :=
  let a := memo n f
  fun i => if i < n then aget a i else f i

theorem cache_eq {α : Type} [Inhabited α] (n : ℕ) (f : ℕ → α) : cache n f = f := by
  funext i
  unfold cache
  split
  · exact aget_memo f (by assumption)
  · rfl

structure Candidate where
  b : FreeBoxes
  X : ℕ → RB
  check : Bool

instance : Inhabited Candidate :=
  ⟨⟨⟨RB.zero,RB.zero,RB.zero,RB.zero⟩,fun _ => RB.zero,false⟩⟩

def candidate (plus : Bool) (B : FreeBoxes) (Y : ℕ → RB) : Candidate :=
  let y := cache 74 Y
  ⟨B,cache 74 (enclose plus y),checkSize plus B y⟩

def Candidate.bracket (C : Candidate) := bracketB C.b C.X

def Candidate.coeff (C : Candidate) (i : FinIndex) := C.X (position i.1.val i.2)

structure Candidate.Valid (C : Candidate) (b : Free) (x : Coeff FinIndex) : Prop where
  free : C.b.Mem b
  contains : Contains C.X x
  size : SizeBounds b x

variable {C : Candidate} {b : Free} {v : Coeff FinIndex}

theorem Candidate.Valid.coeff (h : C.Valid b v) (i : FinIndex) :
    (C.coeff i).Mem (v i) := by
  rw [Candidate.coeff,position_eq i]
  exact h.contains i

theorem Candidate.Valid.bracket (h : C.Valid b v) :
    C.bracket.Mem (Bracket.ofCoefficients b v) :=
  bracketB_mem h.free h.contains

variable {plus : Bool} {Y : ℕ → RB} {B : FreeBoxes} {D A S : RB}

theorem candidate_valid (I : FiniteInverse σ) (h : CloseMatrix σ plus)
    (hb : B.Mem b) (hy : Contains Y v) (hc : (candidate plus B Y).check) :
    (candidate plus B Y).Valid b (I.V (-v)) := by
  simp only [candidate,cache_eq] at hc ⊢
  obtain ⟨hs,hm⟩ := size_sound I h hb hy hc
  exact ⟨hb,hm,hs⟩

def signedCandidates (k : Profile) (D A S : RB) (plus : Bool) :=
  cache (rowCount k + 1) fun i =>
    candidate plus (freeB k D S i) (rhsB k D A S i)

def solutionData (C : ℕ → Candidate) : SolutionData :=
  ⟨fun i => (C i).b,fun i => (C i).coeff⟩

variable {k : Profile} {I : FiniteInverse σ}

def ValidTable (C : ℕ → Candidate) (I : FiniteInverse σ) (k : Profile) (d a : ℝ) : Prop :=
  ∀ i ≤ degreeBound k, (C i).Valid (free k d σ i) (x I k d a i)

theorem signed_valid (I : FiniteInverse σ) (h : CloseMatrix σ plus)
    (hd : 1 ≤ d) (hD : D.Mem d) (ha : A.Mem a) (hs : S.Mem σ)
    (hc : ∀ i ≤ degreeBound k, (signedCandidates k D A S plus i).check) :
    ValidTable (signedCandidates k D A S plus) I k d a := by
  simp only [signedCandidates,cache_eq] at hc ⊢
  exact fun i hi => candidate_valid I h (freeB_mem hd hD hs hi) (rhsB_mem hd hD ha hs hi) (hc i hi)

theorem ValidTable.size {X : ℕ → Candidate} (h : ValidTable X I k d a) : VectorTest I k d a :=
  fun i hi => (h i hi).size

theorem ValidTable.data {X : ℕ → Candidate} (h : ValidTable X I k d a) :
    (solutionData X).Valid I k d a :=
  ⟨fun i hi => (h i hi).free,fun i hi => (h i hi).coeff⟩

def checkPair (M P : Candidate) : Bool :=
  M.check && P.check &&
    (M.bracket.blend (RB.ofInt 1) P.bracket).check &&
    (M.bracket.blend (RB.ofInt (-1)) P.bracket).check

theorem checkPair_spec {M P : Candidate} (h : checkPair M P) : M.check ∧ P.check ∧
    ∀ σ : ℝ, |σ| = 1 → ∃ s : RB, s.Mem σ ∧ (M.bracket.blend s P.bracket).check := by
  simp only [checkPair,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hm,hp⟩,h₁⟩,h₂⟩ := h
  refine ⟨hm,hp,fun σ hσ => ?_⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
  · exact ⟨_,by simpa using RB.mem_ofInt 1,h₁⟩
  · exact ⟨_,by simpa using RB.mem_ofInt (-1),h₂⟩

theorem pair_positive {M P : Candidate} {m p : Free} {u v : Coeff FinIndex}
    (hm : M.Valid m u) (hp : P.Valid p v) (h : checkPair M P) (hσ : |σ| = 1) :
    (Bracket.half σ (Bracket.ofCoefficients m u) (Bracket.ofCoefficients p v)).Positive := by
  obtain ⟨s,hs,hc⟩ := (checkPair_spec h).2.2 σ hσ
  exact (BracketB.Mem.blend hs hm.bracket hp.bracket).positive hc

end Rows
end Vortex.Repulsive
end
