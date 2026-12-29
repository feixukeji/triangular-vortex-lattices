import ExactCertificates.TaylorColumns
import ExactEnergy.RepulsiveCases

/-!
# Clipping the large-K envelope

The breakpoints use the common denominator 200. The radius of the
ball encoding each endpoint is retained in the corresponding integer
offset. Only the piece valid near a node permits division by the square
of its offset.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Set Vortex.Repulsive Filter
open scoped Topology
namespace Compact
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

inductive Piece where
  | initial | quadratic | zero | negative | beyond | dual
  deriving DecidableEq

namespace Piece

def start : Piece → ℤ
  | .initial | .dual => 0
  | .quadratic => 150
  | .zero => 216
  | .negative => 250
  | .beyond => 400

def stop : Piece → ℤ
  | .initial => 150
  | .quadratic => 216
  | .zero => 250
  | .negative => 400
  | .beyond | .dual => 13800

noncomputable def term (u : ℝ) (p : Piece) (t : ℝ) :=
  match p with
  | .initial => 3 * nodeQ 1
  | .quadratic => nodeQ 1 * (u-(t-1)+5*(t-1)^2)
  | .negative => -(1/1000000)
  | .zero | .beyond | .dual => 0

theorem select (u : ℝ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 69) :
    ∃ p : Piece, p ≠ .dual ∧ t ∈ Icc ((p.start:ℝ)/200) ((p.stop:ℝ)/200) ∧
      envelope u t = p.term u t := by
  unfold envelope
  dsimp only
  split
  · split
    · refine ⟨.initial,by decide,?_,rfl⟩
      norm_num [start,stop]
      constructor <;> linarith
    split
    · refine ⟨.quadratic,by decide,?_,rfl⟩
      norm_num [start,stop]
      constructor <;> linarith
    split
    · refine ⟨.zero,by decide,?_,rfl⟩
      norm_num [start,stop]
      constructor <;> linarith
    · refine ⟨.negative,by decide,?_,rfl⟩
      norm_num [start,stop]
      constructor <;> linarith
  · refine ⟨.beyond,by decide,?_,rfl⟩
    norm_num [start,stop]
    constructor <;> linarith

def lBound (p : Piece) (i : Panel) :=
  max (lo i) (((RB.ofFrac p.start 200).sub (centerB i)).lo)

def rBound (p : Piece) (i : Panel) :=
  min (hi i) (((RB.ofFrac p.stop 200).sub (centerB i)).hi)

theorem clipped {p : Piece} {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i))
    (hp : t ∈ Icc ((p.start:ℝ)/200) ((p.stop:ℝ)/200)) :
    (p.lBound i:ℝ) ≤ (t-center i)*2^128 ∧ (t-center i)*2^128 ≤ (p.rBound i:ℝ) := by
  have hb (k : ℤ) : ((RB.ofFrac k 200).sub (centerB i)).Mem ((k:ℝ)/200 - center i) :=
    RB.mem_sub (by simpa using RB.mem_ofFrac k (q := 200) (by decide)) (center_mem i)
  unfold lBound rBound
  rw [Int.cast_max,Int.cast_min]
  refine ⟨max_le (offset ht).1 ((RB.lo_le (hb p.start)).trans ?_),
    le_min (offset ht).2 (le_trans ?_ (RB.le_hi (hb p.stop)))⟩
  · exact mul_le_mul_of_nonneg_right (sub_le_sub hp.1 le_rfl) (by positivity)
  · exact mul_le_mul_of_nonneg_right (sub_le_sub hp.2 le_rfl) (by positivity)

def quotient (p : Piece) (i : Panel) : Bool :=
  (center8 i == 8 * anchor i) &&
    match p with
    | .quadratic => anchor i == 1
    | .beyond => 3 ≤ anchor i
    | .dual => true
    | _ => false

theorem quotient_center {p : Piece} {i : Panel} (h : p.quotient i) :
    center i = (anchor i:ℝ) := by
  have he : center8 i = 8 * anchor i := by
    unfold quotient at h
    rw [Bool.and_eq_true] at h
    exact beq_iff_eq.mp h.1
  rw [center,he]
  push_cast
  ring

theorem quotient_valid {p : Piece} {i : Panel} (h : p.quotient i) (hp : p ≠ .dual) (u : ℝ) :
    envelope u =ᶠ[𝓝 (center i)] p.term u := by
  rw [quotient_center h]
  cases p <;> simp [quotient] at h hp
  · rw [h.2,Int.cast_one]
    exact envelope_at_first u
  · have hh : (3:ℝ) ≤ anchor i := by exact_mod_cast h.2
    exact envelope_after_two u (by linarith)

def coeff (U : RB) (p : Piece) (j : ℕ) : RB :=
  match p with
  | .initial => if j = 2 then (Bounds.qB 1).mulInt 3 else RB.zero
  | .quadratic =>
      (Bounds.qB 1).mul (if j = 0 then RB.ofInt 5
        else if j = 1 then RB.ofInt (-11) else U.add (RB.ofInt 6))
  | .negative => if j = 2 then RB.ofFrac (-1) 1000000 else RB.zero
  | .zero | .beyond | .dual => RB.zero

noncomputable def realCoeff (u : ℝ) (p : Piece) (j : ℕ) : ℝ :=
  match p with
  | .initial => if j = 2 then 3 * nodeQ 1 else 0
  | .quadratic => nodeQ 1 * (if j = 0 then 5 else if j = 1 then -11 else u+6)
  | .negative => if j = 2 then -(1/1000000) else 0
  | .zero | .beyond | .dual => 0

theorem coeff_mem {U : RB} {u : ℝ} (hu : U.Mem u) (p : Piece) (j : ℕ) :
    (p.coeff U j).Mem (p.realCoeff u j) := by
  have hq : (Bounds.qB 1).Mem (nodeQ 1) := Bounds.q_mem (n := 1) (by decide)
  cases p
  · simp only [coeff,realCoeff]
    split
    · simpa using RB.mem_mulInt 3 hq
    · exact RB.mem_zero
  · apply RB.mem_mul hq
    split
    · simpa using RB.mem_ofInt 5
    split
    · simpa using RB.mem_ofInt (-11)
    · exact RB.mem_add hu (by simpa using RB.mem_ofInt 6)
  · exact RB.mem_zero
  · simp only [coeff,realCoeff]
    split
    · simpa [neg_div] using RB.mem_ofFrac (-1) (q := 1000000) (by decide)
    · exact RB.mem_zero
  · exact RB.mem_zero
  · exact RB.mem_zero

def boxes (p : Piece) (U : RB) (i : Panel) : Boxes :=
  Model.hornerBoxes (p.coeff U) (centerB i)
    (fun j => if j = 0 then RB.ofInt 1 else RB.zero) (order i) 2

theorem model {U : RB} {u : ℝ} (hu : U.Mem u) (p : Piece) (i : Panel) (t : ℝ) :
    Model (p.term u) (center i) t (order i+2) (p.boxes U i) := by
  have he : p.term u = fun v => Model.hornerPoly (p.realCoeff u) 2 v * 1 := by
    funext v
    cases p <;> norm_num [term,realCoeff,Model.hornerPoly]
    ring
  rw [he]
  have h₁ : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1
  exact (Model.constant h₁).polynomial_mul (le_trans (by decide) (order_ge i)) (center_mem i)
    2 (fun j _ => coeff_mem hu p j)

end Piece
end Compact
end
end TriangularVortexLattices.ExactCertificates
