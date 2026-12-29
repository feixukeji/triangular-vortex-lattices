import ExactEnergy.RepulsiveSize

/-!
# A fixed-point lower bound on the far half-line

Using the actual far poles (including the two at zero) we bound the
absolute pole loss at 69. Each reciprocal decreases thereafter.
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

set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def farList : List ℤ := [0,25,27,28,31,36,37,39,40,43,45,48,49,52,55,57]

theorem farList_eq : farList.toFinset = Far.farNodes := by decide +kernel

def position (n : ℤ) (s : Bool) : ℕ :=
  2 * ((List.range 37).findIdx (fun i => listedNode (2*i) == n)) + (if s then 1 else 0)

lemma position_eq (j : FinIndex) : position j.1.val j.2 = serial j := by
  have he : ∀ i : Fin 74, position (listedNode i.val) (listedSlope i.val) = i.val := by
    decide +kernel
  rw [(serial_correct j).1,(serial_correct j).2,he]

structure BracketB where
  base : RB
  c : ℤ → RB
  slope : ℤ → RB

def BracketB.Mem (B : BracketB) (w : Bracket) : Prop :=
  B.base.Mem w.base ∧ ∀ n ∈ Far.farNodes, (B.c n).Mem (w.c n) ∧ (B.slope n).Mem (w.d n)

def bracketB (B : Compact.FreeBoxes) (X : ℕ → RB) : BracketB :=
  ⟨B.background,fun n => if n = 0 then B.doublePole else X (position n false),
    fun n => if n = 0 then B.simplePole else X (position n true)⟩

theorem bracketB_mem {B : Compact.FreeBoxes} {b : Free} {X : ℕ → RB} {x : Coeff FinIndex}
    (hb : B.Mem b) (hx : Contains X x) :
    (bracketB B X).Mem (Bracket.ofCoefficients b x) := by
  refine ⟨hb.1,fun n hn => ?_⟩
  rcases Far.mem_farNodes.mp hn with rfl|⟨hn,_,hle⟩
  · have h₀ : (0:ℤ) ∉ finiteNodes := by decide
    simpa only [bracketB,Bracket.ofCoefficients,ite_true,dite_eq_right h₀] using hb.2.2
  · have hf := (mem_finiteNodes n).mpr ⟨hn,by omega⟩
    have he (s : Bool) : position n s = (serial (⟨n,hf⟩,s)).val := position_eq (⟨n,hf⟩,s)
    simp only [bracketB,Bracket.ofCoefficients,hn.1.ne',ite_false,dite_eq_left hf,he]
    exact ⟨hx _,hx _⟩

def blend (s A B : RB) := (A.add (s.mul B)).divNat 2

def BracketB.blend (s : RB) (A B : BracketB) : BracketB :=
  ⟨Rows.blend s A.base B.base, fun n => Rows.blend s (A.c n) (B.c n),
    fun n => Rows.blend s (A.slope n) (B.slope n)⟩

theorem blend_mem {s A B : RB} {a b : ℝ} (hs : s.Mem σ) (ha : A.Mem a) (hb : B.Mem b) :
    (blend s A B).Mem (1/2 * (a + σ*b)) := by
  rw [one_div,inv_mul_eq_div]
  simpa only [blend,Nat.cast_ofNat] using RB.mem_divNat (k := 2) (by decide) (RB.mem_add ha (RB.mem_mul hs hb))

theorem BracketB.Mem.blend {s : RB} {A B : BracketB} {v w : Bracket} (hs : s.Mem σ)
    (ha : A.Mem v) (hb : B.Mem w) :
    (BracketB.blend s A B).Mem (Bracket.half σ v w) := by
  refine ⟨blend_mem hs ha.1 hb.1,fun n hn => ?_⟩
  exact ⟨blend_mem hs (ha.2 n hn).1 (hb.2 n hn).1,blend_mem hs (ha.2 n hn).2 (hb.2 n hn).2⟩

def BracketB.loss (B : BracketB) (n : ℤ) :=
  let q := (69-n).toNat
  ((B.c n).divNat (q^2)).absHi + ((B.slope n).divNat q).absHi

def BracketB.check (B : BracketB) : Bool :=
  decide ((2:ℤ)^128 + 10000 * ((farList.map B.loss).sum:ℤ) ≤ 10000 * B.base.lo)

variable {B : BracketB} {w : Bracket}

theorem BracketB.Mem.loss (h : B.Mem w) (n : ℤ) (hn : n ∈ Far.farNodes) :
    (|w.c n| / (69-n)^2 + |w.d n| / (69-n)) * 2^128 ≤ (B.loss n : ℝ) := by
  have hp : 0 < 69-(n:ℝ) := by linarith [Far.farNode_le hn]
  have hq : 0 < 69-n := by exact_mod_cast hp
  have hq' : 0 < (69-n).toNat := by omega
  have he : ((69-n).toNat:ℝ) = 69-n := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hq.le]; push_cast; rfl
  have hc := RB.abs_le_absHi (RB.mem_divNat (pow_pos hq' 2) (h.2 n hn).1)
  have hd := RB.abs_le_absHi (RB.mem_divNat hq' (h.2 n hn).2)
  rw [Nat.cast_pow,he,abs_div,abs_of_nonneg (sq_nonneg (69-(n:ℝ)))] at hc
  rw [he,abs_div,abs_of_pos hp] at hd
  rw [BracketB.loss,Nat.cast_add,add_mul]
  exact add_le_add hc hd

theorem BracketB.Mem.positive (h : B.Mem w) (hc : B.check) : w.Positive := by
  have hs : Far.bracketLoss w.c w.d * 2^128 ≤ ((farList.map B.loss).sum : ℝ) := by
    rw [← List.sum_toFinset B.loss (by decide : farList.Nodup),farList_eq,
      Nat.cast_sum,Far.bracketLoss,Finset.sum_mul]
    exact Finset.sum_le_sum h.loss
  have ht : (2:ℝ)^128 + 10000 * ((farList.map B.loss).sum:ℝ) ≤ 10000 * B.base.lo := by
    have he := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true hc)
    simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] at he
    exact he
  refine w.positive_of_test (Or.inl ?_)
  linarith only [hs,ht,RB.lo_le h.1]

end Rows
end Vortex.Repulsive
end
