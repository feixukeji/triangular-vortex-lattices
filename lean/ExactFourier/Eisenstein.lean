import ExactFourier.PairRotation
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Similar triangular lattices and their exact index

The matrix for multiplication by an Eisenstein integer acts on integral
coordinates in the basis 1, exp(iπ/3). Its determinant counts cosets, including
the noncyclic case, such as multiplication by 2.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 500000

def EisensteinNorm (K : ℕ) : Prop :=
  ∃ k l : ℤ, (K : ℤ) = k ^ 2 + k * l + l ^ 2

def eis (a : Label) : ℂ := a 0 + (a 1 : ℂ) * triTau

def eisNorm (a : Label) : ℤ := a 0 ^ 2 + a 0 * a 1 + a 1 ^ 2

def eisConj (a : Label) : Label := ![a 0 + a 1, -a 1]

lemma eis_conj (a : Label) : eis (eisConj a) = conj (eis a) := by
  have ht : conj triTau = 1 - triTau := by
    apply Complex.ext <;> norm_num [triTau]
  simp [eis, eisConj, ht]
  ring

lemma eisNorm_conj (a : Label) : eisNorm (eisConj a) = eisNorm a := by
  simp [eisNorm, eisConj]
  ring

lemma norm_eis_sq (a : Label) : ‖eis a‖ ^ 2 = (eisNorm a : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← eis_conj]
  simp only [eis, eisConj, eisNorm, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination -(a 1 : ℂ) ^ 2 * triTau_sq

lemma eis_ne_zero {K : ℕ} (hK : 0 < K) {a : Label} (ha : eisNorm a = K) : eis a ≠ 0 := by
  intro he
  have h := norm_eis_sq a
  rw [he, ha, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  exact hK.ne (by exact_mod_cast h)

def eisMatrix (a : Label) : Matrix (Fin 2) (Fin 2) ℤ := !![a 0, -a 1; a 1, a 0 + a 1]

def eisMul (a : Label) : Label →ₗ[ℤ] Label := Matrix.toLin' (eisMatrix a)

lemma eisMul_eq (a k : Label) :
    eisMul a k = ![a 0 * k 0 - a 1 * k 1, a 1 * k 0 + (a 0 + a 1) * k 1] := by
  funext i
  fin_cases i <;> simp [eisMul, eisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma eis_mul (a k : Label) : eis (eisMul a k) = eis a * eis k := by
  rw [eisMul_eq]
  simp only [eis, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination -(a 1 : ℂ) * (k 1 : ℂ) * triTau_sq

lemma triRot_lat_eis (r : ℂ) (hr : ‖r‖ = 1) (a : Label) :
    (triRot r hr).lat a = r * triLength * eis a := by
  rw [triRot_lat]
  change r * ((a 0 : ℂ) * triBasis 0 + (a 1 : ℂ) * triBasis 1) = _
  rw [triBasis_zero, triBasis_one, eis]
  ring

lemma triRot_lat_mul (r : ℂ) (hr : ‖r‖ = 1) (a k : Label) :
    (triRot r hr).lat (eisMul a k) = eis a * (triRot r hr).lat k := by
  rw [triRot_lat_eis, eis_mul, triRot_lat_eis]
  ring

lemma triRot_shell (r : ℂ) (hr : ‖r‖ = 1) (j : Label) :
    triBeta * ‖(triRot r hr).lat j‖ ^ 2 = (eisNorm j : ℝ) := by
  rw [triRot_lat, norm_mul, hr, one_mul, norm_tri_lat_sq, mul_div_cancel₀ _ triBeta_pos.ne']
  unfold eisNorm
  push_cast
  rfl

lemma triRot_lat_injective (r : ℂ) (hr : ‖r‖ = 1) : Function.Injective (triRot r hr).lat := by
  intro x y he
  apply ak_inj (triRot r hr)
  rw [ak, ak, he]

lemma eisMatrix_det (a : Label) : (eisMatrix a).det = eisNorm a := by
  simp [eisMatrix, Matrix.det_fin_two, eisNorm]
  ring

abbrev EisQuotient (a : Label) := Label ⧸ LinearMap.range (eisMul a)

theorem eis_quotient_card {K : ℕ} (hK : 0 < K) {a : Label} (ha : eisNorm a = K) :
    Nat.card (EisQuotient a) = K := by
  have hinj : Function.Injective (eisMul a) := Matrix.mulVec_injective_of_det_ne_zero
    (M := eisMatrix a) (by rw [eisMatrix_det, ha]; exact_mod_cast hK.ne')
  have h := Submodule.natAbs_det_equiv (LinearMap.range (eisMul a))
    (LinearEquiv.ofInjective _ hinj)
  change (LinearMap.det (eisMul a)).natAbs = Nat.card (EisQuotient a) at h
  rw [← h, eisMul, LinearMap.det_toLin', eisMatrix_det, ha, Int.natAbs_natCast]

theorem EisensteinNorm.exists_label {K : ℕ} (h : EisensteinNorm K) :
    ∃ a, eisNorm a = (K : ℤ) := by
  obtain ⟨k,l,he⟩ := h
  exact ⟨![k,l],he.symm⟩

/-- Below nine the only possibilities above one are the three classified cases. -/
theorem EisensteinNorm.small {K : ℕ} (h : EisensteinNorm K) (hK : 1 < K) :
    K = 3 ∨ K = 4 ∨ K = 7 ∨ 9 ≤ K := by
  obtain ⟨k,l,he⟩ := h
  by_cases h9 : 9 ≤ K
  · exact Or.inr (Or.inr (Or.inr h9))
  have hh : k ^ 2 + l ^ 2 ≤ 16 := by nlinarith [sq_nonneg (k+l)]
  have hk : -4 ≤ k ∧ k ≤ 4 := by constructor <;> nlinarith [sq_nonneg l]
  have hl : -4 ≤ l ∧ l ≤ 4 := by constructor <;> nlinarith [sq_nonneg k]
  obtain ⟨hk₁,hk₂⟩ := hk
  obtain ⟨hl₁,hl₂⟩ := hl
  interval_cases k <;> interval_cases l <;> norm_num at he <;> omega

end
end Vortex
