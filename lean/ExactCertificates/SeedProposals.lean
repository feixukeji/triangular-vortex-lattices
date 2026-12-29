import ExactCertificates.SeedTable
import Lean

namespace TriangularVortexLattices.ExactCertificates.Bounds
/-- Cache repeated factors while proposing the remaining packed sums.
Each proposed integer is separately checked against `seedPack` by the
kernel, so the cache is outside the proof. -/
def proposeSeedBlocks (a n : ℕ) : List (ℤ × ℤ) :=
  let samples := (List.range n).map fun k =>
    let s := a+k
    (((List.range 184).map (seedWave s)).toArray,
     ((List.range 56).map (seedDensity s)).toArray)
  (List.range 12).map fun b =>
    samples.foldl (init := ((0 : ℤ),(0 : ℤ))) fun acc sample =>
      let (ws,ds) := sample
      let left := fun i : ℕ => if b < 8 then ws[20*b+i]?.getD SQC.CB.zero
        else if i < 2 then ds[54+i]?.getD SQC.CB.zero else SQC.CB.zero
      let right := fun j : ℕ => if b < 8 then ds[j]?.getD SQC.CB.zero
        else ws[54*(b-8)+j]?.getD SQC.CB.zero
      let product := fun coord : SQC.CB → ℤ =>
        Packed.packF (coord ∘ left) * Packed.packG (coord ∘ right)
      (acc.1 + product SQC.CB.re, acc.2 + product SQC.CB.im)

open Lean Elab Term in
elab "computeSeed% " a:num n:num : term => do
  let data := toExpr (proposeSeedBlocks a.getNat n.getNat)
  return mkApp (← elabTerm (← `(fun l : List (ℤ × ℤ) => fun b : ℕ => l[b]?.getD 0)) none) data

end TriangularVortexLattices.ExactCertificates.Bounds
