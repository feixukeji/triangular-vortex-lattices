import ExactEnergy.RepulsivePack
import Lean

/-!
# Certified packed trial columns

The elaborator computes a list of integer candidates. The kernel independently
checks that every column equals the signed packing of the corresponding
column of the trial inverse.
-/

namespace Vortex.Repulsive.Rows.Packing
open TriangularVortexLattices.ExactCertificates
open Interpolation SQC BlockData

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

open Lean Elab Term in
local elab "trialCols% " s:ident : term => do
  let positive := s.getId == `positive
  return toExpr ((List.range 74).map fun j => pack (val (cols positive) j))

private def negativeCols : List ℤ := trialCols% negative
private def positiveCols : List ℤ := trialCols% positive

def column (plus : Bool) (j : ℕ) :=
  ((if plus then positiveCols else negativeCols)[j]?).getD 0

theorem column_eq (plus : Bool) (j : Fin 74) :
    column plus j = pack (val (cols plus) j) := by
  revert j plus
  decide +kernel

def fastProduct (plus : Bool) (Y : ℕ → RB) :=
  sumInt (fun m => column plus m * (-(Y m).mid)) 74

theorem fastProduct_eq (plus : Bool) (Y : ℕ → RB) : fastProduct plus Y = product plus Y := by
  rw [fastProduct,product,sumInt_eq,sumInt_eq]
  exact Finset.sum_congr rfl fun j hj =>
    congrArg (· * (-(Y j).mid)) (column_eq plus ⟨j,Finset.mem_range.mp hj⟩)

end Vortex.Repulsive.Rows.Packing
