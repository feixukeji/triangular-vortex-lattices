import ExactEnergy.RepulsiveFastInput

/-!
# Generating trial solution rows

This module proposes integer values only. The proof checks them against
the signed interpolation problem before using any coordinate.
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

set_option maxRecDepth 9000
set_option maxHeartbeats 8000000

/-- A column of the right-hand side with the common data evaluated once. -/
private structure Sample where
  slope : Bool
  g : DataJet
  L : DataJet
  R : DataJet
  bg : DataJet
  per : DataJet
  db : DataJet
  sm : DataJet
  factor : RB
  shift : RB
  coeff₁ : ℤ
  coeff₂ : ℤ
  P : ℤ

private def sampleFunction (k : Profile) (D A S : RB) (plus : Bool) (den : ℤ) (m : ℕ) :=
  let n := listedNode m
  let slope := listedSlope m
  let T := RB.ofInt n
  let g := DataJet.gaussian D A T
  let L := DataJet.horner lagCoeffB T 10
  let R := DataJet.targetR k D A T
  let bg := backgroundJet S n
  let per := periodicJet S n
  let db := poleJet .double S n
  let sm := poleJet .simple S n
  let factor := fastFactor n
  let shift := fastShift n
  let coeff₁ := (den*(1+2^512))/(n+2^512)
  let coeff₂ := coeff₁/(n+2^512)
  let P := column plus m
  Sample.mk slope g L R bg per db sm factor shift coeff₁ coeff₂ P

private def Sample.dot (t : Sample) (den : ℤ) (i : ℕ) (B : FreeBoxes) (c e : RB) :=
    let ⟨slope,g,L,R,bg,per,db,sm,factor,shift,coeff₁,coeff₂,P⟩ := t
    let base := g.mul ((DataJet.constant c).sub (L.scale e))
    let wave := (((bg.scale B.background).add (per.scale B.periodic)).add
      (db.scale B.doublePole)).add (sm.scale B.simplePole)
    let F := base.add wave
    let pick := fun (x : ℤ) => (x >>> (512*i)) % (2^512)
    let v := RB.ofFrac (pick coeff₁) (pick den).toNat
    let w := RB.ofFrac (pick coeff₂) (pick den).toNat
    let y := F.v.add (R.v.mul v)
    let z := F.slope.add ((R.slope.mul v).sub (R.v.mul w))
    let b := factor.mul (if slope then z.add (shift.mul y) else y)
    P * -b.mid

def generate (k : Profile) (n : ℤ) (plus : Bool) : List ℤ :=
  let D := RB.ofInt n
  let A := match k with
    | .upper => upperB D
    | .lower => lowerB D
    | _ => plusBall
  let S := if plus then plusBall else minusBall
  let den := denEval k (2^512)
  let cols := (List.range 74).map (sampleFunction k D A S plus den)
  let quotient := fun (j : ℕ) => den / (1 + 2^512)^j
  (List.range (rowCount k + 1)).map fun i =>
    let pick := fun (x : ℤ) (h : ℕ) => (x >>> (512*h)) % (2^512)
    let cubic := fun (j : ℕ) =>
      RB.ofFrac (if j ≤ i then pick (quotient j) (i-j) else 0) (pick den i).toNat
    let B := if k = .lower then
      repulsiveFreeB S ((RB.ofInt 1).sub
        (((cubic 1).mulInt 20).mul (invB ((sigmaB D).mulInt 21))))
      else freeB k D S i
    let c := if k = .plus then
      ((((RB.ofFrac 73 400).add ((RB.ofFrac 17 250).mul (cubic 1))).add
        ((RB.ofFrac 3 125).mul (cubic 2))).add ((RB.ofFrac 3 250).mul (cubic 3))).neg
      else constantB k i
    let e := decimalB k 3 i
    (cols.map fun f => f.dot den i B c e).sum

def generateEdge (u plus : Bool) : ℤ :=
  let U := if u then RB.ofFrac 1 30 else RB.zero
  let B := if plus then plusFreeB else minusFreeB
  let S := if plus then plusBall else minusBall
  fastProduct plus (edgeRight U B S)

end Packing

end Rows
end Vortex.Repulsive
end
