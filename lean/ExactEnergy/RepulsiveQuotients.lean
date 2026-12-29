import ExactEnergy.RepulsiveRHS

/-!
# Random access to the two node-polynomial coefficients

A division at the integer 2^512 supplies all proposed coefficients of
a polynomial quotient. Kernel comparisons with synthetic division
validate every digit consumed by the interpolation vector.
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
namespace Packing

set_option maxRecDepth 18000
set_option maxHeartbeats 26000000

def quotient₁ (k : Profile) (n : ℤ) : ℤ :=
  (denEval k (2^512)*(1+2^512))/(n+2^512)

def quotient₂ (k : Profile) (n : ℤ) : ℤ :=
  quotient₁ k n/(n+2^512)

def extractCoeff (w : ℤ) (i : ℕ) := (w >>> (512*i)) % (2^512)

def massValue (k : Profile) (n : ℤ) (i : ℕ) := extractCoeff (quotient₁ k n) i
def massSlope (k : Profile) (n : ℤ) (i : ℕ) := extractCoeff (quotient₂ k n) i

def exactCoefficients (k : Profile) : Prop :=
  ∀ j : Fin 37, ∀ i : Fin (rowCount k + 1),
    let n := listedNode (2*j.val)
    massValue k n i = valueCoeff k n i ∧ massSlope k n i = slopeCoeff k n i

instance (k : Profile) : Decidable (exactCoefficients k) := by
  unfold exactCoefficients
  infer_instance

theorem exactCoefficients_all (k : Profile) : exactCoefficients k := by
  cases k <;> decide +kernel

theorem coefficient_correct {k : Profile} {n : ℤ} {i : ℕ} (hn : n ∈ finiteNodes)
    (hi : i ≤ degreeBound k) :
    massValue k n i = valueCoeff k n i ∧ massSlope k n i = slopeCoeff k n i := by
  let m := serial ((⟨n,hn⟩,false) : FinIndex)
  have h : n = listedNode m.val := (serial_correct (⟨n,hn⟩,false)).1
  have he : listedNode (2*(m.val/2)) = listedNode m.val := by
    unfold listedNode
    rw [show 2*(m.val/2)/2 = m.val/2 by omega]
  have he' := exactCoefficients_all k ⟨m.val/2,by omega⟩
    ⟨i,by rw [rowCount_eq]; omega⟩
  change massValue k (listedNode (2*(m.val/2))) i = valueCoeff k (listedNode (2*(m.val/2))) i ∧
    massSlope k (listedNode (2*(m.val/2))) i = slopeCoeff k (listedNode (2*(m.val/2))) i at he'
  rwa [he,← h] at he'

end Packing

end Rows
end Vortex.Repulsive
end
