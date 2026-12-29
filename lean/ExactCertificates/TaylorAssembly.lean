import ExactCertificates.TaylorTests

/-!
# Coefficient assembly for all the compact parameter tests

The small-K certificates consist of real-ball enclosures for the finite
solution rows, the target coefficients and the adjacent weight ratios.
This file constructs each polynomial test from those enclosures. All
checks use integers once the input balls have been chosen.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Set Elimination Vortex.Repulsive Interpolation
namespace Compact

set_option maxRecDepth 3800
set_option maxHeartbeats 1150000

def pad (m : ℕ) (a : Boxes) : Boxes := fun j => if j ≤ m then a j else RB.zero

def fractionB (w : ℕ → ℤ) (j : ℕ) : RB := RB.ofFrac (w j) (w (j+1)+w j).toNat

noncomputable def fraction (k : Profile) (j : ℕ) := weight k j / (weight k (j+1)+weight k j)

theorem fractionB_mem {k : Profile} {w : ℕ → ℤ}
    (hw : ∀ j ≤ degreeBound k, w j = (denominator k).coeff j)
    {j : ℕ} (hj : j < degreeBound k) : (fractionB w j).Mem (fraction k j) := by
  have h : 0 < w (j+1) + w j := by
    rw [hw _ hj,hw _ hj.le]
    exact add_pos (denominator_coeff_pos k hj) (denominator_coeff_pos k hj.le)
  have he := RB.mem_ofFrac (w j) (q := (w (j+1)+w j).toNat) (by omega)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h.le,Int.cast_add] at he
  unfold fractionB fraction weight
  rw [hw _ hj.le,hw _ hj] at he ⊢
  exact he

def testBoxes (d : ℕ) (i : Panel) (f : ℕ → RB) (a : ℕ → Boxes) (b : Boxes) : ℕ → Boxes
  | 0 => addBoxes (Model.mulX (centerB i) (order i+10) (a 0)) b
  | j+1 =>
      if j < d then
        let z := f j
        addBoxes (addBoxes
          (scaleBoxes ((RB.ofInt 1).sub z) (Model.mulX (centerB i) (order i+10) (a (j+1))))
          (scaleBoxes z (pad (order i+10) (a j)))) b
      else addBoxes (pad (order i+10) (a d)) b

theorem test_model {k : Profile} {i : Panel} {t : ℝ}
    {f : ℕ → RB} (hf : ∀ j < degreeBound k, (f j).Mem (fraction k j))
    {p : ℕ → ℝ → ℝ} {a : ℕ → Boxes}
    (ha : ∀ j ≤ degreeBound k, Model (p j) (center i) t (order i+10) (a j))
    {r : ℝ → ℝ} {b : Boxes} (hb : Model r (center i) t (testOrder i) b)
    (j : ℕ) (_hj : j < degreeBound k+2) :
    Model (test k p r j) (center i) t (testOrder i) (testBoxes (degreeBound k) i f a b j) := by
  cases j with
  | zero => exact ((ha 0 (Nat.zero_le _)).variable_mul (by omega) (center_mem i)).add hb
  | succ j =>
    rw [test,testBoxes]
    split
    next hj' =>
      have hw := add_pos (weight_pos k (show j+1 ≤ degreeBound k from hj')) (weight_pos k hj'.le)
      have he : (fun t => interiorTest k t (r t) (fun l => p l t) j) =
          (fun t => (1-fraction k j)*(t*p (j+1) t)) + (fun t => fraction k j*p j t) + r := by
        funext u
        simp only [interiorTest,Pi.add_apply,fraction]
        field_simp
        ring
      rw [he]
      have h₁ : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1
      have hz := hf j hj'
      refine Model.add (Model.add ?_ ?_) hb
      · exact ((ha _ hj').variable_mul (by omega) (center_mem i)).scale (RB.mem_sub h₁ hz)
      · exact ((ha _ hj'.le).pad (by omega)).scale hz
    next => exact ((ha _ le_rfl).pad (by omega)).add hb

def adjustedBoxes (i : Panel) (a : Boxes) :=
  addBoxes a (pad (order i+2) (marginBoxes i))

theorem adjusted_model {q : ℕ → ℝ → ℝ} {i : Panel} {j : ℕ} {t : ℝ} {a : Boxes}
    (ha : Model (q j) (center i) t (order i+10) a) :
    Model (adjusted i q j) (center i) t (order i+10) (adjustedBoxes i a) := by
  have he : adjusted i q j = q j + (fun u : ℝ => -(1/10^6)*(u-anchor i)^2) := by
    funext u
    rw [adjusted,Pi.add_apply]
    ring
  rw [he]
  exact ha.add ((margin_model i t).pad_to (by omega) 8)

def assembled (d : ℕ) (f : ℕ → RB) (a : Panel → ℕ → Boxes) (b : Panel → Boxes) (i : Panel) :=
  testBoxes d i f (fun j => adjustedBoxes i (a i j)) (b i)

theorem checked_of_models {k : Profile} {f : ℕ → RB}
    (hf : ∀ j < degreeBound k, (f j).Mem (fraction k j))
    {q : ℕ → ℝ → ℝ} {a : Panel → ℕ → Boxes}
    (ha : ∀ i j, j ≤ degreeBound k → ∀ t ∈ Icc (left i) (right i),
      Model (q j) (center i) t (order i+10) (a i j))
    {r : ℝ → ℝ} {b : Panel → Boxes}
    (hb : ∀ i t, t ∈ Icc (left i) (right i) → Model r (center i) t (testOrder i) (b i))
    {cancel : Bool} (h₀ : cancel → r 0 = 0)
    (hc : ∀ i, checkPanel (degreeBound k) cancel i (assembled (degreeBound k) f a b i)) :
    Checked k q r := by
  refine ⟨cancel,_,h₀,?_,hc⟩
  intro i j hj t ht
  exact test_model hf (fun l hl => adjusted_model (q := q) (j := l) (ha i l hl t ht))
    (hb i t ht) j hj

end Compact
end
end TriangularVortexLattices.ExactCertificates
