import ExactEnergy.RepulsiveCandidate

/-!
# Sound finite verification for each parameter family

Each Boolean test includes the coefficient norms, absolute bracket
bounds, and the full collection of Taylor tests on the 76 panels.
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

def allRows (k : Profile) (f : ℕ → Bool) := allUpto f (rowCount k + 1)

theorem allRows_spec {k : Profile} {f : ℕ → Bool} (hf : allRows k f) :
    ∀ i ≤ degreeBound k, f i := by
  rw [allRows,rowCount_eq] at hf
  exact fun i hi => allUpto_spec hf i (Nat.lt_succ_of_le hi)

def allPanels (f : Panel → Bool) :=
  allUpto (fun i => if h : i < 76 then f ⟨i,h⟩ else false) 76

theorem allPanels_spec {f : Panel → Bool} (hf : allPanels f) (i : Panel) : f i := by
  have h := allUpto_spec hf i.val i.isLt
  simpa only [dite_eq_left i.isLt] using h

def minusBall := RB.ofInt (-1)
def plusBall := RB.ofInt 1

theorem minusBall_mem : minusBall.Mem (-1) := by simpa [minusBall] using RB.mem_ofInt (-1)
theorem plusBall_mem : plusBall.Mem 1 := by simpa [plusBall] using RB.mem_ofInt 1

def scalarCheck (k : Profile) : Bool :=
  let C := signedCandidates k plusBall plusBall minusBall false
  allRows k (fun i => (C i).check && (C i).bracket.check) &&
    allPanels (checkTarget k (targetB k plusBall plusBall) ((solutionData C).fourier (-1)))

def bilateralCheck (k : Profile) (D A : RB) : Bool :=
  let M := signedCandidates k D A minusBall false
  let P := signedCandidates k D A plusBall true
  let B := targetB k D A
  allRows k (fun i => checkPair (M i) (P i)) &&
    allPanels (checkTarget k B (Compact.bilateral (solutionData M) (solutionData P) 1)) &&
    allPanels (checkDual k B (solutionData M) (solutionData P))

def endpointCheck (U : RB) : Bool :=
  let M := candidate false minusFreeB (endpointRhs U minusFreeB minusBall)
  let P := candidate true plusFreeB (endpointRhs U plusFreeB plusBall)
  checkPair M P && allPanels (checkEndpoint U M.coeff P.coeff)

variable (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
    (hm : CloseMatrix (-1) false) (hp : CloseMatrix 1 true)

include Im hm in
theorem scalarCheck_sound {k : Profile} (hc : scalarCheck k) : ScalarRows Im k := by
  simp only [scalarCheck,Bool.and_eq_true] at hc
  obtain ⟨hr,ht⟩ := hc
  have he (i : ℕ) (hi : i ≤ degreeBound k) := Bool.and_eq_true_iff.mp (allRows_spec hr i hi)
  have hM := signed_valid Im hm le_rfl plusBall_mem plusBall_mem minusBall_mem (k := k)
    (fun i hi => (he i hi).1)
  exact ⟨hM.size,fun i hi => (hM i hi).bracket.positive (he i hi).2,
    checked_scalar_rows (targetB_valid k le_rfl plusBall_mem plusBall_mem) hM.data
      (allPanels_spec ht)⟩

include Im Ip hm hp in
theorem bilateralCheck_sound {k : Profile} {D A : RB}
    (hd : 1 ≤ d) (hD : D.Mem d) (hA : A.Mem a) (hc : bilateralCheck k D A) :
    BilateralRows Im Ip k d a := by
  simp only [bilateralCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨hr,ht⟩,hu⟩ := hc
  have he := allRows_spec hr
  have hM := signed_valid Im hm hd hD hA minusBall_mem (k := k)
    (fun i hi => (checkPair_spec (he i hi)).1)
  have hP := signed_valid Ip hp hd hD hA plusBall_mem (k := k)
    (fun i hi => (checkPair_spec (he i hi)).2.1)
  obtain ⟨hv,hw⟩ := checked_bilateral_rows (targetB_valid k hd hD hA) hM.data hP.data
    (allPanels_spec ht) (allPanels_spec hu)
  exact ⟨hM.size,hP.size,fun σ hσ i hi =>
    pair_positive (hM i hi) (hP i hi) (he i hi) hσ,hv,hw⟩

include Im Ip hm hp in
theorem endpointCheck_sound {U : RB} {u : ℝ} (hu : U.Mem u) (hc : endpointCheck U) :
    BilateralChecks Im Ip (envelope u) 1 := by
  simp only [endpointCheck,Bool.and_eq_true] at hc
  obtain ⟨hr,ht⟩ := hc
  obtain ⟨hm',hp',_⟩ := checkPair_spec hr
  have hM := candidate_valid Im hm minusFree_mem (endpointRhs_mem hu minusFree_mem minusBall_mem) hm'
  have hP := candidate_valid Ip hp plusFree_mem (endpointRhs_mem hu plusFree_mem plusBall_mem) hp'
  exact ⟨hM.size,hP.size,fun _ hσ => pair_positive hM hP hr hσ,
    endpoint_bound hu hM.coeff hP.coeff (allPanels_spec ht)⟩

end Rows
end Vortex.Repulsive
end
