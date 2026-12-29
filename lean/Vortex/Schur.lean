import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8.2. Solving the infinite block system

The tail space can be any real Banach space, in particular ℓ¹ of pairs
of remote coefficients. The estimates use the sum of the two block norms.
The norm on the product type itself is never used.
-/
noncomputable section
namespace Vortex.Schur

variable {F T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]

/-- Composed operator in the Schur complement of M. -/
def remainder (V : F →L[ℝ] F) (B : T →L[ℝ] F) (C : F →L[ℝ] T) (E : T →L[ℝ] T) :=
  C.comp (V.comp B) - E

omit [CompleteSpace T] in
/-- The bound η₀ from (system). -/
theorem norm_remainder (V : F →L[ℝ] F) (B : T →L[ℝ] F) (C : F →L[ℝ] T) (E : T →L[ℝ] T) :
    ‖remainder V B C E‖ ≤ ‖E‖ + ‖C‖ * ‖V‖ * ‖B‖ := by
  rw [add_comm, mul_assoc]
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  exact (C.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (V.opNorm_comp_le _) (norm_nonneg _))

private lemma neumann (R : T →L[ℝ] T) {η : ℝ} (hr : ‖R‖ ≤ η) (hη : η < 1) (y : T) :
    ∃ x, x - R x = y ∧ ‖x‖ ≤ ‖y‖ / (1 - η) ∧ ∀ z, z - R z = y → z = x := by
  have hbij : Function.Bijective (1 - R : T →L[ℝ] T) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_one_sub_of_norm_lt_one (hr.trans_lt hη))
  obtain ⟨x, hx⟩ := hbij.2 y
  change x - R x = y at hx
  refine ⟨x,hx,?_,fun z hz => hbij.1 (hz.trans hx.symm)⟩
  have hh := R.le_of_opNorm_le hr x
  have hs := norm_sub_norm_le x (R x)
  rw [hx] at hs
  rw [le_div_iff₀ (sub_pos.mpr hη)]
  linarith

/-- Once the finite inverse is given, the remote coefficients are uniquely
determined, with the sharper bound needed in (correction). -/
theorem tail_solution (V : F →L[ℝ] F) (B : T →L[ℝ] F)
    (C : F →L[ℝ] T) (E : T →L[ℝ] T) {η : ℝ}
    (h : ‖E‖ + ‖C‖ * ‖V‖ * ‖B‖ ≤ η) (hη : η < 1) (f : F) (t : T) :
    ∃ z, C (V (f - B z)) + (z + E z) = t ∧
      ‖z‖ ≤ ‖t - C (V f)‖ / (1 - η) ∧
      ∀ w, C (V (f - B w)) + (w + E w) = t → w = z := by
  have iff_eq (z : T) : C (V (f - B z)) + (z + E z) = t ↔
      z - remainder V B C E z = t - C (V f) := by
    rw [eq_sub_iff_add_eq]
    simp only [remainder, sub_apply, ContinuousLinearMap.comp_apply,
      map_sub]
    rw [show C (V f) - C (V (B z)) + (z + E z) = z - (C (V (B z)) - E z) + C (V f) by abel]
  obtain ⟨x,hx,hn,hu⟩ := neumann _ ((norm_remainder V B C E).trans h) hη (t - C (V f))
  exact ⟨x,(iff_eq x).mpr hx,hn,fun w hw => hu w ((iff_eq w).mp hw)⟩

def inverseBound (m b c η : ℝ) := m + (1 + m*b)*(1 + c*m)/(1-η)

omit [CompleteSpace T] in
private theorem back_bound (V : F →L[ℝ] F) (B : T →L[ℝ] F)
    (C : F →L[ℝ] T) {η : ℝ} (hη : η < 1) {f : F} {t z : T}
    (hz : ‖z‖ ≤ ‖t - C (V f)‖ / (1 - η)) :
    ‖V (f - B z)‖ + ‖z‖ ≤ inverseBound ‖V‖ ‖B‖ ‖C‖ η * (‖f‖ + ‖t‖) := by
  have h₁ := (C.le_opNorm (V f)).trans
    (mul_le_mul_of_nonneg_left (V.le_opNorm f) (norm_nonneg _))
  have h₂ : ‖t - C (V f)‖ ≤ (1 + ‖C‖ * ‖V‖) * (‖f‖ + ‖t‖) := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [h₁,norm_nonneg f,show 0 ≤ ‖C‖ * ‖V‖ * ‖t‖ by positivity]
  have h₃ := hz.trans (div_le_div_of_nonneg_right h₂ (sub_nonneg.mpr hη.le))
  have h₄ := (V.le_opNorm (f - B z)).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add le_rfl (B.le_opNorm z))) (norm_nonneg _))
  calc
    _ ≤ ‖V‖ * (‖f‖ + ‖t‖) + (1 + ‖V‖ * ‖B‖) * ‖z‖ := by
      linarith only [h₄,show 0 ≤ ‖V‖ * ‖t‖ by positivity]
    _ ≤ ‖V‖ * (‖f‖ + ‖t‖) + (1 + ‖V‖ * ‖B‖) *
        ((1 + ‖C‖ * ‖V‖) * (‖f‖ + ‖t‖) / (1 - η)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (by positivity))
    _ = _ := by unfold inverseBound; ring

/-- Existence, ℓ¹ estimate and uniqueness for the full signed system.
M and V are finite inverse operators. Neither tail truncation nor a bound on
the number of nonzero tail coordinates occurs in the statement. -/
theorem solve (M V : F →L[ℝ] F) (B : T →L[ℝ] F) (C : F →L[ℝ] T) (E : T →L[ℝ] T)
    (hMV : ∀ x, M (V x) = x) (hVM : ∀ x, V (M x) = x)
    {η : ℝ} (h : ‖E‖ + ‖C‖ * ‖V‖ * ‖B‖ ≤ η) (hη : η < 1) (f : F) (t : T) :
    ∃ x z, M x + B z = f ∧ C x + (z + E z) = t ∧
      ‖x‖ + ‖z‖ ≤ inverseBound ‖V‖ ‖B‖ ‖C‖ η * (‖f‖ + ‖t‖) ∧
      ∀ y w, M y + B w = f → C y + (w + E w) = t → y = x ∧ w = z := by
  obtain ⟨z,hz,hn,hu⟩ := tail_solution V B C E h hη f t
  refine ⟨V (f - B z),z,by rw [hMV,sub_add_cancel],hz,back_bound V B C hη hn,?_⟩
  intro y w hy hw
  have he : y = V (f - B w) := by rw [← hy,add_sub_cancel_right,hVM]
  rw [he] at hw
  have he' := hu w hw
  exact ⟨he.trans (by rw [he']),he'⟩

/-- The bound in (correction) for a residual supported on the tail. -/
theorem correction (M V : F →L[ℝ] F) (B : T →L[ℝ] F) (C : F →L[ℝ] T) (E : T →L[ℝ] T)
    (hMV : ∀ x, M (V x) = x)
    {η : ℝ} (h : ‖E‖ + ‖C‖ * ‖V‖ * ‖B‖ ≤ η) (hη : η < 1) (t : T) :
    ∃ x z, M x + B z = 0 ∧ C x + (z + E z) = t ∧
      ‖z‖ ≤ ‖t‖ / (1 - η) ∧ x = -V (B z) ∧ ‖x‖ ≤ ‖V‖ * ‖B‖ * ‖z‖ := by
  obtain ⟨z,hz,hn,_⟩ := tail_solution V B C E h hη 0 t
  simp only [zero_sub,map_neg,map_zero,sub_zero] at hz hn
  refine ⟨-V (B z),z,by rw [map_neg,hMV,neg_add_cancel],by simpa using hz,hn,rfl,?_⟩
  rw [norm_neg, mul_assoc]
  exact (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))

end Vortex.Schur
