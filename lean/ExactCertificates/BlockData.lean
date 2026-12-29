module
public import ExactCertificates.Basic
meta import Lean

/-!
# Integer data for the two finite matrices

The files supply trial central values and approximate right inverses. All
bounds on their products are decided using the Lean kernel. The analytic
error of the Fourier entries is kept separate from this calculation.
-/
namespace TriangularVortexLattices.ExactCertificates.BlockData
open Lean Elab Term in
local elab "blockTable% " key:str src:term : term => do
  let .lit (.strVal text) ← elabTerm src (some (mkConst ``String))
    | throwError "expected a JSON string literal"
  let parsed : Except String (List ℕ) := do
    let obj ← Json.parse text
    let rows ← (← obj.getObjVal? key.getString).getArr?
    rows.toList.mapM fun row => do
      let xs ← row.getArr?
      let values ← xs.toList.mapM fun x => x.getInt?
      let offset : ℤ := 2^95
      if values.length != 74 || values.any (fun x => x < -offset || offset ≤ x) then
        throw "unexpected dimensions or oversized integer"
      return values.foldr (fun x y => (x + offset).toNat + (2^96)*y) 0
  match parsed with
  | .ok rows => return toExpr rows
  | .error err => throwError "cannot read matrix {err}"

@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
noncomputable section
abbrev Table := List ℕ

def negRows : Table := blockTable% "negativeRows" (include_str "../data/blocks.json")
def posRows : Table := blockTable% "positiveRows" (include_str "../data/blocks.json")
def negCols : Table := blockTable% "negativeColumns" (include_str "../data/blocks.json")
def posCols : Table := blockTable% "positiveColumns" (include_str "../data/blocks.json")

def scale : ℤ := 10^20
def val (A : Table) (i j : ℕ) : ℤ :=
  (((A[i]?.getD 0 >>> (96*j)) % (2^96) : ℕ) : ℤ) - 2^95

def colNorm (V : Table) (j : ℕ) :=
  ∑ i ∈ Finset.range 74, |val V j i|

def error (A V : Table) (i j : ℕ) : ℤ :=
  (if i = j then scale^2 else 0) - ∑ k ∈ Finset.range 74, val A i k * val V j k

def colError (A V : Table) (j : ℕ) :=
  ∑ i ∈ Finset.range 74, |error A V i j|

theorem negative_norm : ∀ j : Fin 74, colNorm negCols j ≤ 5 * scale := by decide +kernel
theorem positive_norm : ∀ j : Fin 74, colNorm posCols j ≤ 17 * scale := by decide +kernel

theorem negative_one : colError negRows negCols 0 ≤ 10^22 := by decide +kernel

end
end
end TriangularVortexLattices.ExactCertificates.BlockData
