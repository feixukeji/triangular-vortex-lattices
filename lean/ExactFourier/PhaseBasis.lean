import ExactFourier.Orientation

/-!
# Finite interpolation of the translation phases

A square table of mutually orthogonal characters has linearly independent
rows. In particular an orientation class carrying these K characters must
already contain all K components. The same inverse matrix gives a formula
for resolving any further character into this basis.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate Classical

namespace Vortex
noncomputable section

set_option maxHeartbeats 650000

variable {K : ℕ} {S : Torus} {s : Finset (Fin K)} {d : Fin K → ℂ} {B : Fin K → Label}

lemma mode_add_left (a b z : ℂ) : mode (a+b) z = mode a z * mode b z := by
  rw [mode, crs_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

lemma mode_neg_left (a z : ℂ) : mode (-a) z = conj (mode a z) := by
  have h : crs (-a) z = -crs a z := by simp [crs]
  rw [mode,mode,h,← Complex.exp_conj]
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

lemma mode_diff (S : Torus) (k l : Label) (x : ℂ) :
    mode (S.lat (k-l)) x = mode (S.lat k) x * mode (S.lat (-l)) x := by
  rw [sub_eq_add_neg,lat_add,mode_add_left]

lemma mode_left_zero (x : ℂ) : mode 0 x = 1 := by simp [mode,crs]
lemma mode_right_zero (x : ℂ) : mode x 0 = 1 := by simp [mode,crs]

def phaseSum (S : Torus) (d : Fin K → ℂ) (s : Finset (Fin K)) (k : Label) : ℂ :=
  ∑ i ∈ s, mode (S.lat k) (d i)

lemma phaseSum_neg (S : Torus) (d : Fin K → ℂ) (s : Finset (Fin K)) (k : Label) :
    phaseSum S d s (-k) = conj (phaseSum S d s k) := by
  simp only [phaseSum, lat_neg, mode_neg_left, map_sum]

/-- Reconstruction of arbitrary characters together with separation of the
shifts modulo the original lattice. -/
structure PhaseBasis (S : Torus) (d : Fin K → ℂ) (B : Fin K → Label) : Prop where
  distinct : ∀ i l, (∃ j, d i - d l = S.lat j) → i = l
  expand : ∀ k i, mode (S.lat k) (d i) =
    ∑ j, mode (S.lat (B j)) (d i) * (phaseSum S d Finset.univ (k - B j) / K)

theorem phaseBasis_of_orthogonal (hS : S.N = 1) (hs : s.Nonempty)
    (ho : ∀ j l, j ≠ l → phaseSum S d s (B l - B j) = 0) :
    s = Finset.univ ∧ PhaseBasis S d B := by
  let M : Matrix (Fin K) (Fin K) ℂ := fun i j => mode (S.lat (B j)) (d i)
  let N : Matrix (Fin K) (Fin K) ℂ :=
    fun j i => if i ∈ s then mode (S.lat (-B j)) (d i) / s.card else 0
  have hn : (s.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have hnm : N * M = 1 := by
    ext j l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have he (i : Fin K) : N j i * M i l =
        if i ∈ s then mode (S.lat (B l - B j)) (d i) / s.card else 0 := by
      simp only [M,N,ite_mul, zero_mul,mode_diff]
      split <;> ring
    simp only [he, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_div]
    by_cases h : j = l
    · simp [h,lat_zero,mode_left_zero,hn]
    · rw [ite_eq_right h, show (∑ i ∈ s, mode (S.lat (B l - B j)) (d i)) = 0 from ho j l h, zero_div]
  have hmn : M * N = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hnm
  have hu : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_contra h
    have he : (M*N) i i = 1 := by simp [hmn]
    rw [Matrix.mul_apply] at he
    simp [N,h] at he
  refine ⟨hu, fun i l hil => ?_, fun k i => ?_⟩
  · obtain ⟨j,hj⟩ := hil
    have he (b : Fin K) : M i b = M l b := by
      have hh := S.mode_lat (B b) j
      rw [ak, hS, Nat.cast_one, div_one, ← hj, mode_sub, div_eq_iff (show mode (S.lat (B b)) (d l) ≠ 0 from Complex.exp_ne_zero _), one_mul] at hh
      exact hh
    have he' : (M*N) i i = (M*N) l i := by simp only [Matrix.mul_apply, he]
    by_contra h
    simp [hmn,Ne.symm h] at he'
  · let v (i : Fin K) := mode (S.lat k) (d i)
    have he : v = M.mulVec (N.mulVec v) := by rw [Matrix.mulVec_mulVec,hmn,Matrix.one_mulVec]
    have hev (j : Fin K) : N.mulVec v j = phaseSum S d Finset.univ (k - B j) / K := by
      rw [Matrix.mulVec, dotProduct, phaseSum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      simp only [N,hu,Finset.mem_univ,ite_true,Finset.card_univ,Fintype.card_fin,v,mode_diff]
      ring
    refine (congrFun he i).trans ?_
    rw [Matrix.mulVec,dotProduct]
    exact Finset.sum_congr rfl fun j _ => congrArg (M i j * ·) (hev j)

theorem PhaseBasis.correlation (h : PhaseBasis S d B) (k l : Label) :
    phaseSum S d Finset.univ (k - l) = ∑ j, phaseSum S d Finset.univ (B j - l) *
      (phaseSum S d Finset.univ (k - B j) / K) := by
  simp only [phaseSum, mode_diff]
  conv_lhs =>
    enter [2,i,1]
    rw [h.expand k i]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [phaseSum,mode_diff]
  ring

theorem PhaseBasis.single (h : PhaseBasis S d B) (h0 : ∃ i, d i = 0)
    (k : Label) (j : Fin K)
    (hz : ∀ l, l ≠ j → phaseSum S d Finset.univ (k - B l) = 0) :
    ∀ i, mode (S.lat (k - B j)) (d i) = 1 := by
  obtain ⟨o,ho⟩ := h0
  have he (i : Fin K) : mode (S.lat k) (d i) =
      mode (S.lat (B j)) (d i) * (phaseSum S d Finset.univ (k - B j) / K) := by
    rw [h.expand,Finset.sum_eq_single j]
    · intro l _ hl
      rw [hz l hl, zero_div,mul_zero]
    · simp
  have hc := he o
  rw [ho,mode_right_zero,mode_right_zero,one_mul] at hc
  intro i
  rw [mode_diff, he i, ← hc, mul_one, ← mode_diff, sub_self, lat_zero, mode_left_zero]

end
end Vortex
