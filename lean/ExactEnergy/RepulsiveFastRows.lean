import ExactEnergy.RepulsiveGenerate
import Lean

/-!
# Reusing the trial solution in the compact tests

The lookup table is a collection of proposed integers. For each profile,
the check requires exact equality to the matrix product computed from its
own right-hand side. No property of the proposal algorithm is assumed.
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

set_option maxRecDepth 12000
set_option maxHeartbeats 18000000

open Lean Elab Term in
local elab "solutionRows% " p:ident n:num s:ident : term => do
  let k : Profile := if p.getId == `plus then .plus else if p.getId == `minus then .minus
    else if p.getId == `upper then .upper else .lower
  return toExpr (generate k n.getNat (s.getId == `true))

private def tableMinus1Minus : List ℤ := solutionRows% minus 1 false
private def tablePlus1Minus : List ℤ := solutionRows% plus 1 false
private def tableUpper3Minus : List ℤ := solutionRows% upper 3 false
private def tableUpper3Plus : List ℤ := solutionRows% upper 3 true
private def tableLower3Minus : List ℤ := solutionRows% lower 3 false
private def tableLower3Plus : List ℤ := solutionRows% lower 3 true
private def tableUpper4Minus : List ℤ := solutionRows% upper 4 false
private def tableUpper4Plus : List ℤ := solutionRows% upper 4 true
private def tableLower4Minus : List ℤ := solutionRows% lower 4 false
private def tableLower4Plus : List ℤ := solutionRows% lower 4 true
private def tableUpper7Minus : List ℤ := solutionRows% upper 7 false
private def tableUpper7Plus : List ℤ := solutionRows% upper 7 true
private def tableLower7Minus : List ℤ := solutionRows% lower 7 false
private def tableLower7Plus : List ℤ := solutionRows% lower 7 true

open Lean Elab Term in
local elab "edgeRows%" : term => do
  return toExpr [generateEdge false false,generateEdge false true,
    generateEdge true false,generateEdge true true]

def edgeTable : List ℤ := edgeRows%

def proposed (k : Profile) (D : RB) (plus : Bool) : List ℤ :=
  match k with
  | .minus => tableMinus1Minus
  | .plus => tablePlus1Minus
  | .upper =>
    if D.mid == 3*unit then (if plus then tableUpper3Plus else tableUpper3Minus)
    else if D.mid == 4*unit then (if plus then tableUpper4Plus else tableUpper4Minus)
    else if plus then tableUpper7Plus else tableUpper7Minus
  | .lower =>
    if D.mid == 3*unit then (if plus then tableLower3Plus else tableLower3Minus)
    else if D.mid == 4*unit then (if plus then tableLower4Plus else tableLower4Minus)
    else if plus then tableLower7Plus else tableLower7Minus

def prediction (v : ℤ) (i : ℕ) := RB.ofFrac (digit v i) ((10^20)*(2^128))

def computed (plus : Bool) (B : FreeBoxes) (Y : ℕ → RB) (v : ℤ) : Candidate :=
  let X := prediction v
  ⟨B,fun i => (X i).widen (2^128/(2*10^9)+1),
    decide (v = fastProduct plus Y) &&
    (decide (total Y ≤ 40 * 2^128) && decide (total X ≤ 30 * 2^128) &&
    decide (freeTotal B ≤ 450 * 2^128) && decide (remote X * (2*10^9) ≤ 2^128) &&
    decide (radius Y * 10^12 ≤ 2^128))⟩

def rows (k : Profile) (D A S : RB) (plus : Bool) (i : ℕ) : Candidate :=
  computed plus (freeB k D S i) (right k D A S i) ((proposed k D plus)[i]?.getD 0)

def edge (U : RB) (plus : Bool) : Candidate :=
  let B := if plus then plusFreeB else minusFreeB
  let S := if plus then plusBall else minusBall
  let v := edgeTable[(if U.mid == 0 then 0 else 2)+(if plus then 1 else 0)]?.getD 0
  computed plus B (edgeRight U B S) v

end Packing

end Rows
end Vortex.Repulsive
end
