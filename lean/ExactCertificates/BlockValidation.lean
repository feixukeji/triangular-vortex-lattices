import ExactCertificates.Precondition
import ExactCertificates.BlockProducts
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bounds on the two explicit finite blocks

The integer tables are rescaled and transported to the actual coefficient
space in order of increasing node, with the value coordinate first.
We prove invertibility of both central matrices. An entrywise enclosure
of the analytic matrix in the indicated box then suffices for that matrix.
-/
noncomputable section
namespace TriangularVortexLattices.ExactCertificates.Interpolation
open BlockData

def serial : FinIndex ≃ Fin 74 :=
  (Equiv.prodCongr (finiteNodes.orderIsoOfFin finiteNodes_check.1).symm.toEquiv
    finTwoEquiv.symm).trans finProdFinEquiv

lemma sum_serial {G : Type} [AddCommMonoid G] (f : ℕ → G) :
    ∑ i : FinIndex, f (serial i) = ∑ n ∈ Finset.range 74, f n := by
  rw [← Fin.sum_univ_eq_sum_range f]
  exact serial.sum_comp (fun i => f i.val)

def center (A : Table) (i j : FinIndex) :=
  (val A (serial i) (serial j) : ℝ) / (scale:ℝ)

def trial (V : Table) (i j : FinIndex) := center V j i

theorem trial_norm (V : Table) (hv : ∀ j : Fin 74, colNorm V j ≤ 17 * scale)
    (j : FinIndex) : (∑ i, |trial V i j|) ≤ 17 := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have h : ((colNorm V (serial j) : ℤ) : ℝ) ≤ 17 * (scale:ℝ) := by
    exact_mod_cast hv (serial j)
  unfold colNorm at h
  simp only [Int.cast_sum,Int.cast_abs] at h
  simp only [trial,center,abs_div,abs_of_pos hs, ← Finset.sum_div]
  rw [sum_serial (fun n => |(val V (serial j) n : ℝ)|), div_le_iff₀ hs]
  exact h

private theorem residual_entry (A V : Table) (i j : FinIndex) :
    (if i = j then (1:ℝ) else 0) - ∑ k, center A i k * trial V k j =
      (BlockData.error A V (serial i) (serial j) : ℝ) / (scale:ℝ)^2 := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  simp only [BlockData.error,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_ite,
    Int.cast_pow,Int.cast_zero,Fin.val_inj,serial.injective.eq_iff,
    trial,center,div_mul_div_comm, ← sq, ← Finset.sum_div]
  rw [sum_serial (fun n => (val A (serial i) n : ℝ) * (val V (serial j) n : ℝ))]
  split <;> field_simp <;> ring

theorem residual_norm (A V : Table) (hr : ∀ j : Fin 74, colError A V j ≤ 10^22)
    (j : FinIndex) :
    (∑ i, |(if i = j then (1:ℝ) else 0) - ∑ k, center A i k * trial V k j|) ≤
      1/10^18 := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have h : ((colError A V (serial j) : ℤ) : ℝ) ≤ 10^22 := by exact_mod_cast hr (serial j)
  unfold colError at h
  simp only [Int.cast_sum,Int.cast_abs] at h
  simp_rw [residual_entry,abs_div,abs_of_pos (sq_pos_of_pos hs)]
  rw [← Finset.sum_div, sum_serial (fun n => |(BlockData.error A V n (serial j) : ℝ)|),
    div_le_iff₀ (sq_pos_of_pos hs)]
  exact h.trans (by norm_num [scale])

def centralRows (plus : Bool) := if plus then posRows else negRows
def cols (plus : Bool) := if plus then posCols else negCols

theorem trial_bound (plus : Bool) (j : FinIndex) :
    (∑ i, |trial (cols plus) i j|) ≤ 17 := by
  apply trial_norm
  intro k
  cases plus
  · exact (negative_norm k).trans (by norm_num [scale])
  · exact positive_norm k

theorem product_bound (plus : Bool) (j : FinIndex) :
    (∑ i, |(if i = j then (1:ℝ) else 0) -
      ∑ k, center (centralRows plus) i k * trial (cols plus) k j|) ≤ 1/10^18 := by
  apply residual_norm
  intro k
  cases plus
  · exact (all_columns k).1
  · exact (all_columns k).2

theorem central_inverse (plus : Bool) :
    ∃ V : BlockMap, ‖V‖ ≤ 20 ∧
      (∀ x, matrix (center (centralRows plus)) (V x) = x) ∧
      ∀ x, V (matrix (center (centralRows plus)) x) = x := by
  refine bounded_inverse_of_residual _ (matrix (trial (cols plus)))
    (matrix_norm _ (by norm_num) (trial_bound plus)) ?_
  rw [matrix_residual]
  exact matrix_norm _ (by norm_num) (fun j => (product_bound plus j).trans (by norm_num))

theorem inverse_of_enclosure (plus : Bool)
    (ha : ∀ i j, |entry (if plus then 1 else -1) i j - center (centralRows plus) i j| ≤ 1/20000) :
    Nonempty (FiniteInverse (if plus then 1 else -1)) :=
  validate _ _ (trial_bound plus) (fun j => (product_bound plus j).trans (by norm_num)) ha

end TriangularVortexLattices.ExactCertificates.Interpolation
