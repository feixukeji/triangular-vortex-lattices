import ExactCertificates.TaylorCheck

/-!
# The 76 Taylor panels in §8

Endpoints are encoded in eighths before casting to the fixed-point grid.
The first and last panels are clipped to [0,69] and the panel centered
at 2 starts exactly at 15/8.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Set
namespace Compact

abbrev Panel := Fin 76

def center8 (i : Panel) : ℤ := if i.val < 8 then 2*i.val else 8*((i.val:ℤ)-6)
def left8 (i : Panel) := center8 i - if i.val = 0 then 0 else if i.val ≤ 8 then 1 else 4
def right8 (i : Panel) := center8 i + if i.val = 75 then 0 else if i.val < 8 then 1 else 4
def order (i : Panel) : ℕ :=
  if i.val < 8 then 36 else if i.val < 14 then 48 else if i.val < 31 then 36 else 28

/-- The node used for the subtracted quadratic term in each panel. -/
def anchor (i : Panel) : ℤ :=
  [1,1,1,1,1,1,1,1,1,3,4,4,7,7,7,9,9,12,12,13,
   13,16,16,16,19,19,19,21,21,21,25,25,25,27,28,28,31,31,31,31,
   36,36,36,37,37,39,40,40,43,43,43,45,45,48,48,49,49,52,52,52,
   55,55,55,57,57,57,61,61,61,63,64,64,67,67,67,67][i.val]?.getD 1

def centerB (i : Panel) := RB.exact (center8 i * 2^125)
def leftB (i : Panel) := RB.exact (left8 i * 2^125)
def rightB (i : Panel) := RB.exact (right8 i * 2^125)
def lo (i : Panel) := (left8 i - center8 i) * 2^125
def hi (i : Panel) := (right8 i - center8 i) * 2^125

noncomputable def center (i : Panel) := (center8 i:ℝ)/8
noncomputable def left (i : Panel) := (left8 i:ℝ)/8
noncomputable def right (i : Panel) := (right8 i:ℝ)/8

private lemma eighth_mem (m : ℤ) : (RB.exact (m * 2^125)).Mem ((m:ℝ)/8) := by
  rw [RB.Mem,RB.exact]
  dsimp only
  push_cast
  rw [show (m:ℝ)/8 * 2^128 = m*2^125 by ring]
  norm_num

theorem center_mem (i : Panel) : (centerB i).Mem (center i) := eighth_mem _
theorem left_mem (i : Panel) : (leftB i).Mem (left i) := eighth_mem _
theorem right_mem (i : Panel) : (rightB i).Mem (right i) := eighth_mem _

theorem anchor_mem (i : Panel) : anchor i ∈ finiteNodes := by
  have h : ∀ j : Panel, 0 < anchor j ∧ anchor j % 36 ∈ residues ∧ anchor j ≤ 86 := by
    decide +kernel
  exact (mem_finiteNodes _).mpr ⟨⟨(h i).1,(h i).2.1⟩,(h i).2.2⟩

theorem order_ge (i : Panel) : 2 ≤ order i := by unfold order; split_ifs <;> decide

theorem bounds (i : Panel) :
    0 ≤ left i ∧ left i ≤ center i ∧ center i ≤ right i ∧ right i ≤ 69 := by
  have h : ∀ j : Panel,
      0 ≤ left8 j ∧ left8 j ≤ center8 j ∧ center8 j ≤ right8 j ∧ right8 j ≤ 552 := by
    decide +kernel
  obtain ⟨ha,hb,hc,hd⟩ := h i
  have ha' : (0:ℝ) ≤ left8 i := by exact_mod_cast ha
  have hb' : (left8 i:ℝ) ≤ center8 i := by exact_mod_cast hb
  have hc' : (center8 i:ℝ) ≤ right8 i := by exact_mod_cast hc
  have hd' : (right8 i:ℝ) ≤ 552 := by exact_mod_cast hd
  unfold left center right
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem offset {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    (lo i:ℝ) ≤ (t-center i)*2^128 ∧ (t-center i)*2^128 ≤ (hi i:ℝ) := by
  obtain ⟨hl,hr⟩ := ht
  unfold left at hl
  unfold right at hr
  unfold lo hi center
  push_cast
  constructor <;> linarith

theorem segment {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    uIcc (center i) t ⊆ Icc (left i) (right i) := by
  have hb := bounds i
  exact Icc_subset_Icc (le_min hb.2.1 ht.1) (max_le hb.2.2.1 ht.2)

theorem cover {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 69) :
    ∃ i : Panel, t ∈ Icc (left i) (right i) := by
  have adj : ∀ j : Fin 75, right8 j.castSucc = left8 j.succ := by decide +kernel
  have h (i : Panel) (hi : t ≤ right i) : ∃ j : Panel, t ∈ Icc (left j) (right j) := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨0,?_,hi⟩
      simpa only [left,show left8 0 = 0 by decide,Int.cast_zero,zero_div] using ht
    | succ i ih =>
      rcases le_total t (right i.castSucc) with hh | hh
      · exact ih hh
      · rw [right,adj] at hh
        exact ⟨i.succ,hh,hi⟩
  apply h 75
  rw [right,show right8 75 = 552 by decide]
  norm_num
  exact hu

/-- The complete ordinary Taylor test on one panel. -/
theorem panel_nonneg {i : Panel} {a : Boxes} {F : ℝ → ℝ} {m : ℕ}
    (hm : ∀ t ∈ Icc (left i) (right i), Model F (center i) t m a)
    (hc : check a 0 (m+1) (lo i) (hi i) 31) :
    ∀ t ∈ Icc (left i) (right i), 0 ≤ F t :=
  fun t ht => (hm t ht).nonneg (offset ht).1 (offset ht).2 hc

/-- Nodes with known exact double zero allow a quotient test on the full panel. -/
theorem panel_nonneg_double {i : Panel} {a : Boxes} {F : ℝ → ℝ} {m : ℕ}
    (hm : ∀ t ∈ Icc (left i) (right i), Model F (center i) t m a) (hm' : 2 ≤ m)
    (h₀ : F (center i) = 0) (h₁ : deriv F (center i) = 0)
    (hc : check a 2 (m-1) (lo i) (hi i) 31) :
    ∀ t ∈ Icc (left i) (right i), 0 ≤ F t :=
  fun t ht => (hm t ht).nonneg_double hm' h₀ h₁ (offset ht).1 (offset ht).2 hc

end Compact
end
end TriangularVortexLattices.ExactCertificates
