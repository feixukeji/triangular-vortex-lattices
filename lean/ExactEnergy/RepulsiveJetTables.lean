import ExactEnergy.RepulsiveDataFree
import ExactCertificates.Indexing
import Lean

/-!
# Cached jet constants for the finite interpolation block

The node factor, the shift and the value and slope of the three periodic
profiles are independent of the trial vector. The elaborator supplies
integer centers and radii. Kernel checks compare both fields against the
defining interval operations at every one of the 37 finite nodes.
-/
namespace Vortex.Repulsive.Rows.Packing
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open SQC Bounds

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

private def jetPair (x : RB) : ℤ × ℕ := (x.mid,x.rad)

def jetRow (n : ℤ) : List (ℤ × ℕ) :=
  let t := RB.ofInt n
  [jetPair (factorB n), jetPair (shiftJetB n),
   jetPair (Compact.backgroundB true 0 t), jetPair (Compact.backgroundB true 1 t),
   jetPair (Compact.periodicDirectB .double 0 0 t), jetPair (Compact.periodicDirectB .double 0 1 t),
   jetPair (periodicB .double 0 0 t), jetPair (periodicB .double 0 1 t)]

open Lean Elab Term in
local elab "jetTable%" : term => do
  let harmonic := fun (d : ℕ) (t : RB) (dual : Bool) =>
    let f := if dual then shiftedWaveB d t (RB.ofInt 0)
      else Compact.shiftedDirectB d t (RB.ofInt 0)
    let samples := (List.range 16).map f
    (sumC fun k : Fin 16 => ((shiftB k (RB.ofInt 0)).mul (weightB .double)).mul
      (polyB .double (fun i => samples[i]?.getD default) k.val)).reB
  let table := (List.range 86).map fun i =>
    let n : ℤ := i
    let t := RB.ofInt n
    if n ∈ finiteNodes then
      [jetPair (factorB n), jetPair (shiftJetB n),
       jetPair (Compact.backgroundB true 0 t), jetPair (Compact.backgroundB true 1 t),
       jetPair (harmonic 0 t false), jetPair (harmonic 1 t false),
       jetPair (harmonic 0 t true), jetPair (harmonic 1 t true)]
    else []
  return toExpr table

private def jetTable : List (List (ℤ × ℕ)) := jetTable%

def cachedJetRow (n : ℤ) : List (ℤ × ℕ) := jetTable[n.toNat]?.getD []

private def readJet (i : ℕ) (row : List (ℤ × ℕ)) : RB :=
  let x := row[i]?.getD default
  ⟨x.1,x.2⟩

def fastFactor (n : ℤ) : RB := readJet 0 (cachedJetRow n)
def fastShift (n : ℤ) : RB := readJet 1 (cachedJetRow n)
def fastBg (n : ℤ) (j : ℕ) : RB := readJet (2+j) (cachedJetRow n)
def fastDirect (n : ℤ) (j : ℕ) : RB := readJet (4+j) (cachedJetRow n)
def fastPeriodic (n : ℤ) (j : ℕ) : RB := readJet (6+j) (cachedJetRow n)

end Vortex.Repulsive.Rows.Packing

