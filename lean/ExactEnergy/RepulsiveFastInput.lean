import ExactEnergy.RepulsiveJetTables
import ExactEnergy.RepulsiveTargetCache
import ExactEnergy.RepulsiveQuotients
import ExactEnergy.RepulsivePackCache
import ExactEnergy.RepulsivePackedSize
import ExactEnergy.RepulsiveVerification
import ExactCertificates.SeedValues

/-!
# Fixed-point inputs at the 37 finite interpolation nodes

Each wave contributes both its value and slope. The two poles at zero
use the same certified seed table as the compact Taylor test.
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
namespace Packing

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def normalizer (n : ℤ) (v d : RB) (s : Bool) :=
  (fastFactor n).mul (if s then d.add ((fastShift n).mul v) else v)

def poleJet (j : Pole.Order) (S : RB) (n : ℤ) : DataJet :=
  DataJet.zero.add ((DataJet.fromDerivatives (Radial.seedZero j n)).scale S)

def backgroundJet (S : RB) (n : ℤ) : DataJet :=
  DataJet.zero.add ((DataJet.fromDerivatives (fastBg n)).scale S)

def periodicJet (S : RB) (n : ℤ) : DataJet :=
  (DataJet.fromDerivatives (fastDirect n)).add
    ((DataJet.fromDerivatives (fastPeriodic n)).scale S)

def waveJet (B : FreeBoxes) (S : RB) (n : ℤ) : DataJet :=
  ((((backgroundJet S n).scale B.background).add ((periodicJet S n).scale B.periodic)).add
    ((poleJet .double S n).scale B.doublePole)).add ((poleJet .simple S n).scale B.simplePole)

def fastBase (k : Profile) (D A : RB) (n : ℤ) (i : ℕ) :=
  (fastGaussian k D A n).mul ((DataJet.constant (constantB k i)).sub
    ((fastLag n).scale (decimalB k 3 i)))

def fastR (k : Profile) (D A : RB) (n : ℤ) :=
  (DataJet.horner (fun j => RB.ofInt (numeratorCoeff k j)) (RB.ofInt n) 2).mul
    (fastGaussian k D A n)

theorem fastBase_eq (k : Profile) (D A : RB) {n : ℤ} (hn : n ∈ finiteNodes) (i : ℕ) :
    fastBase k D A n i = DataJet.targetBase k D A (RB.ofInt n) i := by
  rw [fastBase,fastGaussian_eq _ _ _ hn,fastLag_eq hn,DataJet.targetBase]

theorem fastR_eq (k : Profile) (D A : RB) {n : ℤ} (hn : n ∈ finiteNodes) :
    fastR k D A n = DataJet.targetR k D A (RB.ofInt n) := by
  rw [fastR,fastGaussian_eq _ _ _ hn,DataJet.targetR]

def packedValue (k : Profile) (n : ℤ) := rowB k (massValue k n)
def packedSlope (k : Profile) (n : ℤ) := rowB k (massSlope k n)

theorem packedValue_eq {k : Profile} {n : ℤ} {i : ℕ} (hn : n ∈ finiteNodes)
    (hi : i ≤ degreeBound k) : packedValue k n i = valueB k n i := by
  rw [packedValue,valueB,rowB,rowB,(coefficient_correct hn hi).1]

theorem packedSlope_eq {k : Profile} {n : ℤ} {i : ℕ} (hn : n ∈ finiteNodes)
    (hi : i ≤ degreeBound k) : packedSlope k n i = slopeB k n i := by
  rw [packedSlope,slopeB,rowB,rowB,(coefficient_correct hn hi).2]

def right (k : Profile) (D A S : RB) (i m : ℕ) :=
  let n := listedNode m
  let F := (fastBase k D A n i).add (waveJet (freeB k D S i) S n)
  let R := fastR k D A n
  let v := packedValue k n i
  let w := packedSlope k n i
  normalizer n (F.v.add (R.v.mul v)) (F.slope.add ((R.slope.mul v).sub (R.v.mul w)))
    (listedSlope m)

def edgeRight (U : RB) (B : FreeBoxes) (S : RB) (m : ℕ) :=
  let n := listedNode m
  let F := (envelopeJet U n).add (waveJet B S n)
  normalizer n F.v F.slope (listedSlope m)

end Packing

end Rows
end Vortex.Repulsive
end
