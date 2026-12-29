import ExactCertificates.TaylorProposal
import ExactCertificates.TaylorReuse
import ExactEnergy.RepulsivePanelTests
import Lean

/-!
# Computing reusable integer factors for the three compact test families

The producer supplies only numerals. Each table is checked by reducing
the original equality in the kernel before the sign predicates are applied.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
namespace Compact.Fast.Packets
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def signedRows (k : Profile) (D A : RB) (plus : Bool) : ℕ → Candidate :=
  Packing.rows k D A (if plus then plusBall else minusBall) plus

def approxRow (v : ℤ) (k : ℕ) :=
  (Packing.prediction v k).widen (2^128/(2*10^9)+1)

def generateRows (k : Profile) (D : RB) (plus : Bool) : Raw :=
  let v := Packing.proposed k D plus
  let f := freeB k D (if plus then plusBall else minusBall)
  proposeX ⟨f,fun i => approxRow ((v[i]?).getD 0)⟩

def endpoint (U : RB) (plus : Bool) : Solutions :=
  singleton (if plus then plusFreeB else minusFreeB) (Packing.edge U plus).X

def generateEdge (right plus : Bool) : Raw :=
  let v := Packing.edgeTable[(if right then 2 else 0)+(if plus then 1 else 0)]?.getD 0
  proposeX (singleton (if plus then plusFreeB else minusFreeB) (approxRow v))

open Lean Elab Term in
elab "solutionFactor% " p:ident n:num s:ident : term => do
  let k : Profile ← match p.getId with
    | `plus => pure .plus
    | `minus => pure .minus
    | `upper => pure .upper
    | `lower => pure .lower
    | _ => throwError "unknown profile"
  return toExpr (generateRows k (RB.ofInt n.getNat) (s.getId == `true))

open Lean Elab Term in
elab "edgeFactor% " r:ident s:ident : term => do
  return toExpr (generateEdge (r.getId == `true) (s.getId == `true))

open Lean Elab Term in
elab "jetFactor% " s:ident i:num : term => do
  let sign : ℤ := if s.getId == `true then 1 else -1
  if h : i.getNat < 76 then
    return toExpr (proposeY basis sign ⟨i.getNat,h⟩)
  throwError "invalid panel index"

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
