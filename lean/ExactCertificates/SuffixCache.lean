import ExactCertificates.FastSamples
import Lean

/-!
# Shared panel coefficients

The two sums at a frequency are constant on pairs of panels. We store
their six integer fields and compare them with the defining finite sums
in the kernel, once per frequency. The elaborator only supplies literals.
-/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def fields (z : CB) := (z.re,z.im,z.rad)
def fromFields (u : ℤ × ℤ × ℕ) : CB := ⟨u.1,u.2.1,u.2.2⟩

open Lean Elab Term in
local elab "suffixStore%" : term => do
  let table := (List.range 27).map fun j =>
    let n := RB.ofInt (freq (2*j))
    (List.range 15).map fun i =>
      (fields (suffixB (2*i) n false), fields (suffixB (2*i) n true))
  return toExpr table

def suffixStore : List (List ((ℤ × ℤ × ℕ) × (ℤ × ℤ × ℕ))) := suffixStore%

def cachedSuffix (i j : ℕ) (b : Bool) : CB :=
  let v := (suffixStore[j/2]?.getD [])[i/2]?.getD default
  fromFields (if b then v.2 else v.1)

def checkSuffix (j : ℕ) := ∀ i : Fin 15, ∀ b : Bool,
    fields (cachedSuffix (2*i.val) (2*j) b) = fields (suffixB (2*i.val) (RB.ofInt (freq (2*j))) b)

instance (j : ℕ) : Decidable (checkSuffix j) := by unfold checkSuffix; infer_instance
private theorem valid0 : checkSuffix 0 := by decide +kernel
private theorem valid1 : checkSuffix 1 := by decide +kernel
private theorem valid2 : checkSuffix 2 := by decide +kernel
private theorem valid3 : checkSuffix 3 := by decide +kernel
private theorem valid4 : checkSuffix 4 := by decide +kernel
private theorem valid5 : checkSuffix 5 := by decide +kernel
private theorem valid6 : checkSuffix 6 := by decide +kernel
private theorem valid7 : checkSuffix 7 := by decide +kernel
private theorem valid8 : checkSuffix 8 := by decide +kernel
private theorem valid9 : checkSuffix 9 := by decide +kernel
private theorem valid10 : checkSuffix 10 := by decide +kernel
private theorem valid11 : checkSuffix 11 := by decide +kernel
private theorem valid12 : checkSuffix 12 := by decide +kernel
private theorem valid13 : checkSuffix 13 := by decide +kernel
private theorem valid14 : checkSuffix 14 := by decide +kernel
private theorem valid15 : checkSuffix 15 := by decide +kernel
private theorem valid16 : checkSuffix 16 := by decide +kernel
private theorem valid17 : checkSuffix 17 := by decide +kernel
private theorem valid18 : checkSuffix 18 := by decide +kernel
private theorem valid19 : checkSuffix 19 := by decide +kernel
private theorem valid20 : checkSuffix 20 := by decide +kernel
private theorem valid21 : checkSuffix 21 := by decide +kernel
private theorem valid22 : checkSuffix 22 := by decide +kernel
private theorem valid23 : checkSuffix 23 := by decide +kernel
private theorem valid24 : checkSuffix 24 := by decide +kernel
private theorem valid25 : checkSuffix 25 := by decide +kernel
private theorem valid26 : checkSuffix 26 := by decide +kernel
private theorem allSuffix (j : Fin 27) : checkSuffix j.val := by
  fin_cases j
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10
  · exact valid11
  · exact valid12
  · exact valid13
  · exact valid14
  · exact valid15
  · exact valid16
  · exact valid17
  · exact valid18
  · exact valid19
  · exact valid20
  · exact valid21
  · exact valid22
  · exact valid23
  · exact valid24
  · exact valid25
  · exact valid26

theorem cachedSuffix_eq (i j : ℕ) (b : Bool) (hi : i < 30) (hj : j < 54) :
    cachedSuffix i j b = suffixB i (RB.ofInt (freq j)) b := by
  have he := congrArg fromFields (allSuffix ⟨j/2,by omega⟩ ⟨i/2,by omega⟩ b)
  change cachedSuffix (2*(i/2)) (2*(j/2)) b =
    suffixB (2*(i/2)) (RB.ofInt (freq (2*(j/2)))) b at he
  have hf : freq (2*(j/2)) = freq j := by
    unfold freq listedNode
    rw [show (20+2*(j/2))/2 = (20+j)/2 by omega]
  rw [hf] at he
  have hc : cachedSuffix (2*(i/2)) (2*(j/2)) b = cachedSuffix i j b := by
    unfold cachedSuffix
    rw [show 2*(i/2)/2 = i/2 by omega,show 2*(j/2)/2 = j/2 by omega]
  rw [← hc,he]
  unfold suffixB
  congr 1
  funext k
  simp only [show (2*(i/2) < 2*k.val) ↔ (i < 2*k.val) by omega]

def storedDensity (s j : ℕ) :=
  let y := ordinate s
  let a := cachedSuffix (s/56) j false
  let b := cachedSuffix (s/56) j true
  (phasePower s j).mul (match which j with
    | .simple => (cpi.mul ic).mul a
    | .double => ((powC cpi 2).mulInt (-1)).mul (b.sub (a.mulRB y)))

theorem storedDensity_eq (s j : ℕ) (hs : s < 1680) (hj : j < 54) :
    storedDensity s j = shiftedDensity s j := by
  unfold storedDensity shiftedDensity
  rw [cachedSuffix_eq _ _ _ (by omega) hj, cachedSuffix_eq _ _ _ (by omega) hj]
  rfl

end TriangularVortexLattices.ExactCertificates.Bounds

