import ExactCertificates.SampleTable
import Lean

/-!
# Candidate sums of 56 outer products per panel

Decimal chunks of 1024 bits are concatenated at elaboration time. They
are untrusted inputs. Each aggregated value is checked against analytic
wave enclosures in the panel proofs.
-/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "packedTable% " src:term : term => do
  let .lit (.strVal text) ← elabTerm src (some (mkConst ``String))
    | throwError "expected a JSON string"
  let parsed : Except String (List (ℤ × ℤ)) := do
    let obj ← Json.parse text
    let table ← obj.getArr?
    table.toList.mapM fun row => do
      let cols ← row.getArr?
      if cols.size != 2 then throw "expected real and imaginary products"
      let readPart (x : Json) : Except String ℤ := do
        let chunks ← (← x.getArr?).toList.mapM fun n => n.getInt?
        return chunks.foldl (fun a b => (a <<< 1024) + b) 0
      return (← readPart cols[0]!, ← readPart cols[1]!)
  match parsed with
  | .ok rows => return toExpr (rows.foldl (· + ·) (0 : ℤ × ℤ))
  | .error err => throwError "cannot read packed sums {err}"

set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

def candidateTotal : ℤ × ℤ := packedTable% (include_str "../data/samples.json")



end TriangularVortexLattices.ExactCertificates.Bounds

