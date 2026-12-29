import ExactCertificates.TaylorRadial
import Lean

/-!
# Candidate initial values and derivatives of transformed pole profiles

Rows are alternating values and slopes. Columns are alternating double
and simple poles, with the two poles at zero in columns 54 and 55.
The proof in TaylorSeeds checks the integer centers against quadrature.
-/

namespace TriangularVortexLattices.ExactCertificates.Compact.Radial
open SQC Pole
open Lean Elab Term in
local elab "seedValues% " src:term : term => do
  let .lit (.strVal text) ← elabTerm src (some (mkConst ``String))
    | throwError "expected a JSON string literal"
  let parsed : Except String (List ℕ) := do
    let obj ← Json.parse text
    let rows ← (← obj.getObjVal? "centers").getArr?
    if rows.size != 184 then throw "expected 184 rows"
    rows.toList.mapM fun row => do
      let cols ← row.getArr?
      let values ← cols.toList.mapM fun x => x.getInt?
      let offset : ℤ := 2^151
      if values.length != 56 || values.any (fun x => x < -offset || offset ≤ x) then
        throw "invalid width or oversized integer"
      return values.foldr (fun x y => (x + offset).toNat + (2^152)*y) 0
  match parsed with
  | .ok rows => return toExpr rows
  | .error err => throwError "cannot read initial values {err}"

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def seedStore : List ℕ := seedValues% (include_str "../data/seeds.json")

def seedMid (i j : ℕ) : ℤ :=
  (((seedStore[i]?.getD 0 >>> (152*j)) % (2^152) : ℕ) : ℤ) - 2^151

def seedRaw (i j : ℕ) : RB :=
  ⟨seedMid i j, if i%2 = 1 then 3807256591901697 else 3701415164494557⟩

def seedCol (j : Pole.Order) (n : ℤ) : ℕ :=
  2 * [25,27,28,31,36,37,39,40,43,45,48,49,52,55,57,61,63,64,67,72,73,75,76,79,81,84,85].idxOf n
    + (match j with | .double => 0 | .simple => 1)

def seed (j : Pole.Order) (n : ℤ) (i : Panel) (k : ℕ) : RB :=
  seedRaw (2*i.val+k) (seedCol j n)

def seedRow (m : ℤ) : ℕ := if m = 1 then 4 else m.toNat+6

def seedZero (j : Pole.Order) (m : ℤ) (k : ℕ) : RB :=
  seedRaw (2*seedRow m+k) (seedCol j 0)

end TriangularVortexLattices.ExactCertificates.Compact.Radial

