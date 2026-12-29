import ExactCertificates.TaylorInput

/-!
# Sharing the coefficients of adjacent parameter tests

The degree arguments used by the shifted and unshifted terms can have
different syntax even when they are the same natural number. A case split
on the degree allows reduction to share equal lookups. This applies at
each of the ten Laguerre steps and to adjacent rows of the final test.
The resulting checker agrees as a Boolean with the original checker,
including every branch of its dyadic subdivision.
-/

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Shared
open SQC
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

def atIndex {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | j+1 => f (j+1)

theorem atIndex_eq {α : Type} (f : ℕ → α) : atIndex f = f := by
  funext n
  cases n <;> rfl

def series (p : Boxes) (x : RB) (a : Boxes) (m : ℕ) : ℕ → Boxes
  | 0 => atIndex (fun j => (p 0).mul (a j))
  | n+1 => atIndex (fun j =>
      ((p (n+1)).mul (if j ≤ m then a j else RB.zero)).add
        (Model.mulX x (m+n) (series p x a m n) j))

theorem series_eq (p : Boxes) (x : RB) (a : Boxes) (m n : ℕ) :
    series p x a m n = Model.hornerBoxes p x a m n := by
  induction n with
  | zero => rw [series,atIndex_eq,Model.hornerBoxes]
  | succ n ih => rw [series,atIndex_eq,ih,Model.hornerBoxes]

def rows (B : TargetData) (Y : ℕ → Boxes) (i : Panel) : ℕ → Boxes :=
  let g := atIndex (gaussianBoxes B.D B.A i)
  let a := atIndex (pad (order i) g)
  let b := series lagCoeffB (centerB i) g (order i) 10
  let c := atIndex (pad (order i+2) (marginBoxes i))
  atIndex fun j => atIndex (addBoxes (addBoxes (addBoxes
    (scaleBoxes (B.C j) a) (scaleBoxes (B.L j).neg b)) (pad (order i) (Y j))) c)

def direct (k : Profile) (B : TargetData) (Y : ℕ → Boxes) (i : Panel) : ℕ → Boxes :=
  let h := atIndex (rBoxes k B.D B.A i)
  let r := atIndex B.ratio
  fun j => atIndex (testBoxes (rowCount k) i r (rows B Y i) h j)

def transformed (k : Profile) (B : TargetData) (Y : ℕ → Boxes) (i : Panel) : ℕ → Boxes :=
  let r := atIndex B.ratio
  let c := atIndex (pad (order i+2) (marginBoxes i))
  let a := atIndex fun j => atIndex (addBoxes (pad (order i) (Y j)) c)
  fun j => atIndex (testBoxes (rowCount k) i r a zeroBoxes j)

theorem direct_eq (k : Profile) (B : TargetData) (Y : ℕ → Boxes) (i : Panel) :
    direct k B Y i = assembled (rowCount k) B.ratio
      (qBoxes B.D B.A B.C B.L (fun _ => Y)) (rBoxes k B.D B.A) i := by
  simp only [direct,rows,atIndex_eq,series_eq,assembled,adjustedBoxes,qBoxes,baseBoxes]

theorem transformed_eq (k : Profile) (B : TargetData) (Y : ℕ → Boxes) (i : Panel) :
    transformed k B Y i = assembled (rowCount k) B.ratio
      (fun _ j => pad (order i) (Y j)) (fun _ => zeroBoxes) i := by
  simp only [transformed,atIndex_eq,assembled,adjustedBoxes]

def target (k : Profile) (B : TargetData) (Y : ℕ → Boxes) (i : Panel) :=
  checkPanel (rowCount k) (cancelFirst k) i (direct k B Y i)

def dual (k : Profile) (B : TargetData) (Y : ℕ → Boxes) (i : Panel) :=
  checkPanel (rowCount k) true i (transformed k B Y i)

theorem target_eq (k : Profile) (B : TargetData) (Y : ℕ → Boxes) (i : Panel) :
    target k B Y i = checkTarget k B (fun _ => Y) i := by
  rw [target,direct_eq,checkTarget]

theorem dual_eq (k : Profile) (B : TargetData) (Y : ℕ → Boxes) (i : Panel) :
    dual k B Y i = checkPanel (rowCount k) true i (assembled (rowCount k) B.ratio
      (fun _ j => pad (order i) (Y j)) (fun _ => zeroBoxes) i) := by
  rw [dual,transformed_eq]

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Shared
