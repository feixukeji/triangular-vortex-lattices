import ExactEnergy.RepulsiveCurvature

/-!
# Identifying the rational bracket of a finite solution

The background and the direct nonperiodic columns with poles through
57 are retained. Their actual removable continuations agree with
P times the rational bracket on the open ray (57, ∞).
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

open Pole

structure Bracket where
  base : ℝ
  c : ℤ → ℝ
  d : ℤ → ℝ

def Bracket.part (w : Bracket) := Far.part w.base w.c w.d

def Bracket.value (w : Bracket) := Far.bracket w.base w.c w.d

def Bracket.half (σ : ℝ) (w z : Bracket) : Bracket :=
  ⟨(1/2)*(w.base + σ*z.base),fun n => (1/2)*(w.c n + σ*z.c n),
    fun n => (1/2)*(w.d n + σ*z.d n)⟩

theorem Bracket.value_half (σ : ℝ) (w z : Bracket) :
    (half σ w z).value = Repulsive.half σ w.value z.value := by
  funext t
  simp only [value,Far.bracket,half,Repulsive.half]
  rw [mul_add σ,add_add_add_comm w.base,mul_add (1/2:ℝ) (w.base+σ*z.base),Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun n _ => by ring)

theorem Bracket.part_half (σ : ℝ) (w z : Bracket) :
    (half σ w z).part = Repulsive.half σ w.part z.part := by
  funext t
  change periodicProduct t * (half σ w z).value t =
    (1/2)*(periodicProduct t*w.value t + σ*(periodicProduct t*z.value t))
  rw [value_half,Repulsive.half]
  ring

def Bracket.Positive (w : Bracket) : Prop := ∀ t, 69 ≤ t → 1/10000 ≤ w.value t

theorem Bracket.positive_of_test (w : Bracket)
    (h : 1/10000 ≤ w.base - Far.bracketLoss w.c w.d ∨
      ∀ x ∈ Icc (0:ℝ) (1/69), 1/10000 ≤ Far.reciprocalBracket w.base w.c w.d x) :
    w.Positive := Far.bracket_certificate w.base w.c w.d h

def Bracket.ofCoefficients (b : Free) (x : Coeff FinIndex) : Bracket :=
  ⟨b.background, fun n => if h : n ∈ finiteNodes then x (⟨n,h⟩,false) else b.doublePole,
    fun n => if h : n ∈ finiteNodes then x (⟨n,h⟩,true) else b.simplePole⟩

def keptFree (b : Free) (t : ℝ) :=
  b.background * periodicProduct t +
    (b.doublePole * poleColumn .double 0 t + b.simplePole * poleColumn .simple 0 t)

def keptColumn (i : FinIndex) : ℝ → ℝ :=
  if i.1.val ∉ coreNodes ∧ i.1.val ≤ 57 then poleColumn (order i.2) i.1 else 0

def kept (b : Free) (x : Coeff FinIndex) (t : ℝ) :=
  keptFree b t + ∑ i : FinIndex, x i * keptColumn i t

theorem kept_column_sum (b : Free) (x : Coeff FinIndex) (t : ℝ) :
    let w := Bracket.ofCoefficients b x
    (∑ i : FinIndex, x i * keptColumn i t) =
      ∑ n ∈ finiteNodes.filter (fun n => n ∉ coreNodes ∧ n ≤ 57),
        (w.c n * poleColumn .double n t + w.d n * poleColumn .simple n t) := by
  dsimp only
  rw [Fintype.sum_prod_type,Finset.sum_filter,← Finset.sum_finset_coe _ finiteNodes]
  apply Finset.sum_congr rfl
  intro n _
  rw [Fintype.sum_bool,add_comm]
  by_cases h : n.val ∉ coreNodes ∧ n.val ≤ 57
  · simp only [keptColumn,h,Bracket.ofCoefficients,dite_eq_left n.property]
    rfl
  · simp [keptColumn,h]

theorem kept_sum (b : Free) (x : Coeff FinIndex) (t : ℝ) :
    let w := Bracket.ofCoefficients b x
    kept b x t = b.background * periodicProduct t + ∑ n ∈ Far.farNodes,
      (w.c n * poleColumn .double n t + w.d n * poleColumn .simple n t) := by
  have h₀ : (0:ℤ) ∉ finiteNodes := by decide
  dsimp only
  rw [kept,kept_column_sum b,Far.farNodes,Finset.sum_insert (by simp [h₀]),keptFree,add_assoc]
  simp only [Bracket.ofCoefficients,dite_eq_right h₀]

theorem kept_eq_part (b : Free) (x : Coeff FinIndex) {t : ℝ} (ht : 57 < t) :
    kept b x t = (Bracket.ofCoefficients b x).part t := by
  rw [kept_sum,Bracket.part,Far.part,Pi.mul_apply,Far.bracket,mul_add,Finset.mul_sum]
  congr 1
  · exact mul_comm _ _
  apply Finset.sum_congr rfl
  intro n hn
  have hr : n%36 ∈ residues := by
    rcases Far.mem_farNodes.mp hn with rfl|h
    · decide
    · exact h.1.2
  have hne : t-n ≠ 0 := by linarith [Far.farNode_le hn]
  rw [(eq_div_iff hne).mpr (pole_simple hr t),
    (eq_div_iff (pow_ne_zero 2 hne)).mpr (pole_double hr t)]
  ring

end Vortex.Repulsive
end
