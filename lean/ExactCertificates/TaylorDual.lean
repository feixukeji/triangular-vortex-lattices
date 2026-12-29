import ExactCertificates.TaylorOffset

/-!
# Interval propagation of the transformed pole recurrence

Two initial enclosures per pole and center suffice for every order.
The recurrence operates on unscaled derivatives and stores the last
three values. Factorial division is done once at the Taylor step.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Pole Bounds
namespace Compact.Radial
set_option maxHeartbeats 1600000
set_option maxRecDepth 4300

def alphaB := piR.mul hB
def alphaSqB := alphaB.mul alphaB
def scaleInvB := ((piR.mul piR).mulInt 4).divNat 3

def midB (k : ℕ) (i : Panel) :=
  (RB.ofInt (k+1)).sub ((alphaB.mulInt 2).mul (centerB i))

def bottomB (k : ℕ) (n : ℤ) (i : Panel) :=
  ((scaleInvB.mulInt n).add (alphaSqB.mul (centerB i))).sub (alphaB.mulInt (2*k+1))

theorem alpha_mem : alphaB.Mem shift := RB.mem_mul mem_piR h_mem

theorem alphaSq_mem : alphaSqB.Mem (shift^2) := by
  rw [sq]
  exact RB.mem_mul alpha_mem alpha_mem

theorem scaleInv_mem : scaleInvB.Mem inverseScale := by
  rw [inverseScale,sq,mul_comm _ (4:ℝ)]
  simpa [scaleInvB] using RB.mem_divNat (k := 3) (by decide) (RB.mem_mulInt 4 (RB.mem_mul mem_piR mem_piR))

theorem mid_mem (k : ℕ) (i : Panel) : (midB k i).Mem (middle k (center i)) := by
  simpa [midB,middle] using RB.mem_sub (RB.mem_ofInt (k+1))
    (RB.mem_mul (RB.mem_mulInt 2 alpha_mem) (center_mem i))

theorem bottom_mem (k : ℕ) (n : ℤ) (i : Panel) :
    (bottomB k n i).Mem (bottom k n (center i)) := by
  simpa [bottomB,bottom,mul_comm inverseScale] using
    RB.mem_sub (RB.mem_add (RB.mem_mulInt n scaleInv_mem) (RB.mem_mul alphaSq_mem (center_mem i)))
      (RB.mem_mulInt (2*k+1) alpha_mem)

def rest (i : Panel) (n : ℤ) (G : Boxes) (k : ℕ) (a b : RB) :=
  (((bottomB k n i).mul b).add (alphaSqB.mul (a.mulInt k))).add (scaleInvB.mul (G k))

theorem rest_mem (i : Panel) (n : ℤ) (k : ℕ) {G : Boxes} {g f : ℝ → ℝ}
    (hg : ∀ l, (G l).Mem (iteratedDeriv l g (center i)))
    {a b : RB} (ha : (a.mulInt k).Mem (prior k f (center i)))
    (hb : b.Mem (iteratedDeriv k f (center i))) :
    (rest i n G k a b).Mem (bottom k n (center i) * iteratedDeriv k f (center i) +
      shift^2 * prior k f (center i) + inverseScale * iteratedDeriv k g (center i)) :=
  RB.mem_add (RB.mem_add (RB.mem_mul (bottom_mem k n i) hb) (RB.mem_mul alphaSq_mem ha))
    (RB.mem_mul scaleInv_mem (hg k))

structure Triple where
  prev : RB
  curr : RB
  next : RB
  deriving Inhabited

def Triple.Valid (v : Triple) (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :=
  (v.prev.mulInt k).Mem (prior k f x) ∧ v.curr.Mem (iteratedDeriv k f x) ∧
    v.next.Mem (iteratedDeriv (k+1) f x)

def step (i : Panel) (n : ℤ) (G : Boxes) (k : ℕ) (v : Triple) : Triple :=
  ⟨v.curr,v.next,
    if center8 i = 0 then
      (rest i n G (k+1) v.curr v.next).neg.divNat (k+2)
    else
      divideOffset (center8 i) ((((midB k i).mul v.next).add
        (rest i n G k v.prev v.curr)).neg)⟩

private theorem move_mem {a : RB} {x y : ℝ} (ha : a.Mem x) (he : x = y) : a.Mem y := he ▸ ha

theorem step_valid (j : Order) {n : ℤ} (hn : n % 36 ∈ residues)
    (i : Panel) {G : Boxes}
    (hg : ∀ l, (G l).Mem (iteratedDeriv l (source j n) (center i)))
    (k : ℕ) {v : Triple} (hv : v.Valid (poleDual j n) (center i) k) :
    (step i n G k v).Valid (poleDual j n) (center i) (k+1) := by
  refine ⟨prior_mem hv.2.1,hv.2.2,?_⟩
  simp only [step]
  split
  next hp =>
    have hz : center i = 0 := by simp [center,hp]
    have he := transformed_jet j hn (k+1) (center i)
    rw [show middle (k+1) (center i) = ((k+2:ℕ):ℝ) by simp [middle,hz]; ring,
      show center i * iteratedDeriv (k+1+2) (poleDual j n) (center i) = 0 by rw [hz,zero_mul],zero_add] at he
    have h := RB.mem_divNat (Nat.succ_pos (k+1))
      (RB.mem_neg (rest_mem i n (k+1) hg (prior_mem hv.2.1) hv.2.2))
    refine move_mem h ?_
    rw [div_eq_iff (by positivity)]
    linear_combination -he
  next hp =>
    refine divideOffset_mem hp (RB.mem_neg (RB.mem_add
      (RB.mem_mul (mid_mem k i) hv.2.2) (rest_mem i n k hg hv.1 hv.2.1))) ?_
    change center i * _ = _
    linear_combination transformed_jet j hn k (center i)

def propagate (i : Panel) (n : ℤ) (G V : Boxes) (k : ℕ) :=
  (iterFn ⟨RB.zero,V 0,V 1⟩ (step i n G) k).curr

theorem propagate_mem (j : Order) {n : ℤ} (hn : n % 36 ∈ residues)
    (i : Panel) {G V : Boxes}
    (hg : ∀ l, (G l).Mem (iteratedDeriv l (source j n) (center i)))
    (hv : ∀ l ≤ 1, (V l).Mem (iteratedDeriv l (poleDual j n) (center i))) (k : ℕ) :
    (propagate i n G V k).Mem (iteratedDeriv k (poleDual j n) (center i)) := by
  have h : (iterFn ⟨RB.zero,V 0,V 1⟩ (step i n G) k).Valid (poleDual j n) (center i) k := by
    induction k with
    | zero => exact ⟨prior_zero_mem _ _,hv 0 (by decide),hv 1 (by decide)⟩
    | succ k ih => exact step_valid j hn i hg k ih
  exact h.2.1

end Compact.Radial
end
end TriangularVortexLattices.ExactCertificates
