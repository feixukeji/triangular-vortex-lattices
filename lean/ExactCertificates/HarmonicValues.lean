import ExactCertificates.HarmonicPacket
import Lean

/-!
# Candidate products for the 76 Taylor panels

The triples are proposed by data/make_harmonics.py. Each limb carries
1024 bits. Only the subsequent per-panel proofs authorize use of these
values as bounds for the analytic columns.
-/

namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxHeartbeats 700000000
set_option maxRecDepth 18000

open Lean Elab Term in
local elab "readHarmonics% " src:term : term => do
  let .lit (.strVal text) ← elabTerm src (some (mkConst ``String))
    | throwError "expected a JSON string"
  let parsed : Except String (List (ℤ × ℤ × ℤ)) := do
    let obj ← Json.parse text
    let table ← obj.getArr?
    if table.size != 152 then throw "expected 76 pairs"
    table.toList.mapM fun row => do
      let cols ← row.getArr?
      if cols.size != 3 then throw "expected three packed products"
      let readPart (x : Json) : Except String ℤ := do
        let chunks ← (← x.getArr?).toList.mapM fun n => n.getInt?
        return chunks.foldl (fun a b => (a <<< 1024) + b) 0
      return (← readPart cols[0]!, ← readPart cols[1]!, ← readPart cols[2]!)
  match parsed with
  | .ok rows => return toExpr rows
  | .error err => throwError "invalid harmonic data {err}"

def packetList : List Packet := readHarmonics% (include_str "../data/harmonics.json")

def packets : AllPackets := fun d i =>
  packetList[2*i.val + (if d then 1 else 0)]?.getD default

def fastBoxes := fromPackets packets

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
