import ExactEnergy.RepulsiveDataJet
import ExactCertificates.Indexing
import Lean

/-!
# Cached Laguerre and Gaussian jets

We check the value and derivative of the Laguerre polynomial and the
unit-amplitude Gaussian factors at every finite node. All amplitudes use
the same cache. Widths outside the four tabulated cases are evaluated
directly, so callers need no restriction on either real ball.
-/

namespace Vortex.Repulsive.Rows.Packing
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open Elimination SQC Bounds Compact

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

private def unpackJet (x : DataJet) : (ℤ × ℕ) × (ℤ × ℕ) :=
  ((x.v.mid,x.v.rad),(x.slope.mid,x.slope.rad))

private def unitExp (D T : RB) : DataJet := ((DataJet.argument T).scale (sigmaB D).neg).exp

private def targetRow (n : ℤ) :=
  let t := RB.ofInt n
  [unpackJet (DataJet.horner lagCoeffB t 10), unpackJet (unitExp (RB.ofInt 1) t),
   unpackJet (unitExp (RB.ofInt 3) t), unpackJet (unitExp (RB.ofInt 4) t),
   unpackJet (unitExp (RB.ofInt 7) t)]

open Lean Elab Term in
local elab "targetTable%" : term => do
  let table := (List.range 86).map fun i =>
    let n : ℤ := i
    if n ∈ finiteNodes then targetRow n else []
  return toExpr table

private def targetTable : List (List ((ℤ × ℕ) × (ℤ × ℕ))) := targetTable%
private def cachedTarget (n : ℤ) := targetTable[n.toNat]?.getD []

private def targetJet (i : ℕ) (r : List ((ℤ × ℕ) × (ℤ × ℕ))) : DataJet :=
  let x := r[i]?.getD default
  ⟨⟨x.1.1,x.1.2⟩,⟨x.2.1,x.2.2⟩⟩

def fastLag (n : ℤ) : DataJet := targetJet 0 (cachedTarget n)

private def isWidth (D : RB) (m : ℤ) : Prop := D.mid = (RB.ofInt m).mid ∧ D.rad = 0

private instance (D : RB) (m : ℤ) : Decidable (isWidth D m) := by unfold isWidth; infer_instance

private theorem isWidth_eq {D : RB} {m : ℤ} (h : isWidth D m) : D = RB.ofInt m := by
  obtain ⟨x,y⟩ := D
  obtain ⟨hx,hy⟩ := h
  exact congrArg₂ RB.mk hx hy

def fastGaussian (_k : Profile) (D A : RB) (n : ℤ) : DataJet :=
  let r := cachedTarget n
  let G := if isWidth D 1 then targetJet 1 r
    else if isWidth D 3 then targetJet 2 r
    else if isWidth D 4 then targetJet 3 r
    else if isWidth D 7 then targetJet 4 r
    else unitExp D (RB.ofInt n)
  G.scale A

private def checkTarget (i : ℕ) : Prop :=
  cachedTarget (listedNode (2*i)) = targetRow (listedNode (2*i))

private instance (i : ℕ) : Decidable (checkTarget i) := by unfold checkTarget; infer_instance

private theorem allTargets : ∀ i : Fin 37, checkTarget i.val := by decide +kernel

private theorem cachedTarget_eq {n : ℤ} (hn : n ∈ finiteNodes) : cachedTarget n = targetRow n := by
  let k := serial ((⟨n,hn⟩,false) : FinIndex)
  have h : n = listedNode k.val := (serial_correct (⟨n,hn⟩,false)).1
  have he : listedNode (2*(k.val/2)) = listedNode k.val := by
    unfold listedNode
    rw [show 2*(k.val/2)/2 = k.val/2 by omega]
  have h' := allTargets ⟨k.val/2, by omega⟩
  change cachedTarget (listedNode (2*(k.val/2))) = targetRow (listedNode (2*(k.val/2))) at h'
  rw [he,← h] at h'
  exact h'

theorem fastLag_eq {n : ℤ} (hn : n ∈ finiteNodes) :
    fastLag n = DataJet.horner Compact.lagCoeffB (RB.ofInt n) 10 := by
  rw [fastLag,cachedTarget_eq hn]
  rfl

theorem fastGaussian_eq (k : Profile) (D A : RB) {n : ℤ} (hn : n ∈ finiteNodes) :
    fastGaussian k D A n = DataJet.gaussian D A (RB.ofInt n) := by
  rw [fastGaussian,cachedTarget_eq hn]
  split_ifs with h1 h3 h4 h7
  · rw [isWidth_eq h1]
    rfl
  · rw [isWidth_eq h3]
    rfl
  · rw [isWidth_eq h4]
    rfl
  · rw [isWidth_eq h7]
    rfl
  · rfl

end Vortex.Repulsive.Rows.Packing
