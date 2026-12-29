import ExactCertificates.TaylorSigns
import ExactEnergy.RepulsiveSlices

/-!
# Evaluation of the more expensive Taylor tests

The bisection predicate here is equal to `check`. Matching on the
integers at each Horner step makes the kernel compute the midpoint and
radius before the next multiplication. The last lemma allows independently
checking successive groups of rows.
-/
namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Strict
open SQC Vortex.Repulsive.Rows.Packing
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def finish (m : ℤ) : ℕ → RB
  | 0 => ⟨m, 0⟩
  | r+1 => ⟨m, r+1⟩

def force : RB → RB
  | ⟨.ofNat 0, r⟩ => finish 0 r
  | ⟨.ofNat (n+1), r⟩ => finish (.ofNat (n+1)) r
  | ⟨.negSucc 0, r⟩ => finish (.negSucc 0) r
  | ⟨.negSucc (n+1), r⟩ => finish (.negSucc (n+1)) r

theorem force_eq (a : RB) : force a = a := by
  rcases a with ⟨(_|_)|(_|_), _|_⟩ <;> rfl

def horner (a : Boxes) (z : RB) (off : ℕ) : ℕ → RB
  | 0 => RB.zero
  | n+1 => force ((a off).add (z.mul (horner a z (off+1) n)))

theorem horner_eq (a : Boxes) (z : RB) (off n : ℕ) :
    horner a z off n = evalBox a z off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => rw [horner, force_eq, ih, evalBox]

def bisect (a : Boxes) (off n : ℕ) (l r : ℤ) : ℕ → Bool
  | 0 => (horner a (force (hull l r)) off n).pos
  | d+1 => (horner a (force (hull l r)) off n).pos ||
      (bisect a off n l ((l+r)/2) d && bisect a off n ((l+r)/2) r d)

theorem bisect_eq (a : Boxes) (off n : ℕ) (l r : ℤ) (d : ℕ) :
    bisect a off n l r d = check a off n l r d := by
  induction d generalizing l r with
  | zero => rw [bisect,force_eq,horner_eq,check]
  | succ d ih => rw [bisect,force_eq,horner_eq,ih,ih,check]

def testAt (c : Bool) (i : Panel) (j : ℕ) (a : Boxes) : Bool :=
  let b := fun k => force (a k)
  if center8 i = 8 * anchor i then bisect b 2 (testOrder i - 1) (lo i) (hi i) 31
  else if c ∧ i.val = 0 ∧ j = 0 then bisect b 1 (testOrder i) (lo i) (hi i) 31
  else bisect b 0 (testOrder i + 1) (lo i) (hi i) 31

def tests (c : Bool) (i : Panel) (a : ℕ → Boxes) (j : ℕ) :=
  testAt c i j (a j)

theorem panel {d : ℕ} {c : Bool} {i : Panel} {a : ℕ → Boxes}
    (h : allUpto (tests c i a) (d+2)) : checkPanel d c i a := by
  have eq : tests c i a = fun j => checkAt c i j (a j) := by
    funext j
    simp only [tests, testAt, bisect_eq, force_eq, checkAt]
  rw [eq] at h
  exact h

theorem groups {f : ℕ → Bool}
    (a : allUpto f 10) (b : slice f 10 10) (c : slice f 20 10) (d : slice f 30 10)
    (e : slice f 40 10) (g : slice f 50 10) (h : slice f 60 10) (j : slice f 70 9) :
    allUpto f 79 :=
  appendSlice (appendSlice (appendSlice (appendSlice (appendSlice
    (appendSlice (appendSlice a b) c) d) e) g) h) j

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Strict
