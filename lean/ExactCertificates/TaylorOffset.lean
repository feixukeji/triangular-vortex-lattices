import ExactCertificates.TaylorRecurrence

/-!
# Enclosures for the direct pole recurrence

The centers are exact multiples of 1/8. Thus the division at a
nonzero offset is an integer scaling followed by division by a natural.
At the pole itself the recurrence shifts the numerator's jets by one.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Pole Bounds
namespace Compact.Radial
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

def divideOffset (p : ℤ) (a : RB) :=
  let r := (a.mulInt 8).divNat p.natAbs
  if p < 0 then r.neg else r

theorem divideOffset_mem {p : ℤ} {a : RB} {x y : ℝ}
    (hp : p ≠ 0) (ha : a.Mem x) (he : (p:ℝ)/8 * y = x) :
    (divideOffset p a).Mem y := by
  have h := RB.mem_divNat (Int.natAbs_pos.mpr hp) (RB.mem_mulInt 8 ha)
  rw [Int.cast_ofNat,Nat.cast_natAbs,Int.cast_abs] at h
  have hr : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  unfold divideOffset
  dsimp only
  split
  next hneg =>
    rw [abs_of_neg (by exact_mod_cast hneg : (p:ℝ) < 0)] at h
    have hh := RB.mem_neg h
    rwa [show -(8*x / -(p:ℝ)) = y by rw [← he]; field_simp] at hh
  next hnonneg =>
    rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt hnonneg : (0:ℝ) ≤ p)] at h
    rwa [show 8*x / (p:ℝ) = y by rw [← he]; field_simp] at h

def directStep (p : ℤ) (G : Boxes) (k : ℕ) (previous : RB) :=
  if p = 0 then (G (k+1)).divNat (k+1)
  else divideOffset p ((G k).sub (previous.mulInt k))

def directAt (i : Panel) (n : ℤ) (G : Boxes) (k : ℕ) :=
  iterFn RB.zero (directStep (center8 i - 8*n) G) (k+1)

theorem prior_mem {k : ℕ} {f : ℝ → ℝ} {x : ℝ} {a : RB}
    (h : a.Mem (iteratedDeriv k f x)) : (a.mulInt (k+1:ℕ)).Mem (prior (k+1) f x) := by
  have hh := RB.mem_mulInt ((k+1:ℕ):ℤ) h
  rw [Int.cast_natCast] at hh
  exact hh

theorem prior_zero_mem (f : ℝ → ℝ) (x : ℝ) :
    (RB.zero.mulInt 0).Mem (prior 0 f x) := by
  rw [prior,Nat.cast_zero,zero_mul]
  simpa using RB.mem_mulInt 0 RB.mem_zero

theorem directStep_mem (j : Order) {n : ℤ} (hn : n % 36 ∈ residues)
    (i : Panel) (k : ℕ) {G : Boxes}
    (hG : ∀ l, (G l).Mem (iteratedDeriv l (directSource j n) (center i)))
    {a : RB} (ha : (a.mulInt k).Mem (prior k (poleColumn j n) (center i))) :
    (directStep (center8 i - 8*n) G k a).Mem (iteratedDeriv k (poleColumn j n) (center i)) := by
  have he : ((center8 i - 8*n:ℤ):ℝ)/8 = center i - n := by
    rw [center]
    push_cast
    ring
  unfold directStep
  split
  next hp =>
    rw [hp,Int.cast_zero,zero_div] at he
    have hd := direct_jet j hn (k+1) (center i)
    rw [← he,zero_mul,zero_add,prior,Nat.succ_sub_one] at hd
    have h := RB.mem_divNat (Nat.succ_pos k) (hG (k+1))
    rw [← hd,mul_div_cancel_left₀ _ (by positivity)] at h
    exact h
  next hp =>
    refine divideOffset_mem hp (RB.mem_sub (hG k) ha) ?_
    rw [he,← direct_jet j hn k (center i),add_sub_cancel_right]

theorem directAt_mem (j : Order) {n : ℤ} (hn : n % 36 ∈ residues)
    (i : Panel) {G : Boxes}
    (hG : ∀ l, (G l).Mem (iteratedDeriv l (directSource j n) (center i))) (k : ℕ) :
    (directAt i n G k).Mem (iteratedDeriv k (poleColumn j n) (center i)) := by
  induction k with
  | zero => exact directStep_mem j hn i 0 hG (prior_zero_mem _ _)
  | succ k ih => exact directStep_mem j hn i (k+1) hG (prior_mem ih)

def directSimple (i : Panel) (n : ℤ) :=
  directAt i n (fun k => backgroundB false k (centerB i))

def directJets (i : Panel) (n : ℤ) : Order → Boxes
  | .simple => directSimple i n
  | .double => directAt i n (directSimple i n)

theorem directJets_mem {n : ℤ} (hn : n % 36 ∈ residues) (i : Panel) (j : Order) (k : ℕ) :
    (directJets i n j k).Mem (iteratedDeriv k (poleColumn j n) (center i)) := by
  have hs : ∀ l, (directSimple i n l).Mem (iteratedDeriv l (poleColumn .simple n) (center i)) :=
    directAt_mem .simple hn i (fun l => backgroundB_mem false l (center_mem i))
  cases j
  · exact hs k
  · exact directAt_mem .double hn i hs k

end Compact.Radial
end
end TriangularVortexLattices.ExactCertificates
