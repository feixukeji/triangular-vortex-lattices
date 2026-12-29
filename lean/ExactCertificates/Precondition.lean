import ExactCertificates.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Validating a trial inverse in the column-sum norm

A residual bound for the central matrix is enlarged by the entrywise
enclosure radius. The true inverse is obtained by a Neumann inverse and
finite-dimensional injectivity. No analytic inverse is given as input.
-/
noncomputable section
namespace TriangularVortexLattices.ExactCertificates.Interpolation

private theorem finite_space : FiniteDimensional ℝ (Coeff FinIndex) := by
  let f : Coeff FinIndex →ₗ[ℝ] (FinIndex → ℝ) :=
    { toFun := fun x => x
      map_add' := fun x y => lp.coeFn_add x y
      map_smul' := fun c x => lp.coeFn_smul c x }
  exact FiniteDimensional.of_injective f (fun _ _ h => lp.ext h)

abbrev BlockMap := Coeff FinIndex →L[ℝ] Coeff FinIndex

theorem bounded_inverse_of_residual (A P : BlockMap) (hp : ‖P‖ ≤ 17)
    (hr : ‖1 - A.comp P‖ ≤ 1/10) : ∃ V : BlockMap, ‖V‖ ≤ 20 ∧ (∀ x, A (V x) = x) ∧ (∀ x, V (A x) = x) := by
  letI : FiniteDimensional ℝ (Coeff FinIndex) := finite_space
  let R : BlockMap := 1 - A.comp P
  have hunit := isUnit_one_sub_of_norm_lt_one (show ‖R‖ < 1 from hr.trans_lt (by norm_num))
  have he : 1 - R = A.comp P := sub_sub_cancel _ _
  rw [he] at hunit
  obtain ⟨e,he⟩ := hunit
  let L : BlockMap := ↑(e⁻¹)
  have hML (x : Coeff FinIndex) : A (P (L x)) = x := by
    have h : A.comp P * L = 1 := by rw [← he]; exact e.val_inv
    exact DFunLike.congr_fun h x
  have hi : Function.Injective A := by
    apply (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mpr
    exact fun x => ⟨P (L x),hML x⟩
  refine ⟨P.comp L, ?_, hML, fun x => hi (hML (A x))⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have hx : R (L x) = L x - x := by
    change L x - A (P (L x)) = _
    rw [hML]
  have h₁ := R.le_of_opNorm_le hr (L x)
  rw [hx] at h₁
  change ‖P (L x)‖ ≤ _
  linarith only [P.le_of_opNorm_le hp (L x), h₁, norm_sub_norm_le (L x) x, norm_nonneg x]

theorem inverse_of_residual {σ : ℝ} (P : BlockMap) (hp : ‖P‖ ≤ 17)
    (hr : ‖1 - (M σ).comp P‖ ≤ 1/10) : Nonempty (FiniteInverse σ) := by
  obtain ⟨V,hv,hr,hl⟩ := bounded_inverse_of_residual (M σ) P hp hr
  exact ⟨V,hv,hr,hl⟩

lemma matrix_sub (a b : FinIndex → FinIndex → ℝ) :
    matrix a - matrix b = matrix (fun i j => a i j - b i j) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  simp only [ContinuousLinearMap.sub_apply,lp.coeFn_sub,Pi.sub_apply,matrix_apply,sub_mul,
    Finset.sum_sub_distrib]

lemma matrix_residual (a v : FinIndex → FinIndex → ℝ) :
    1 - (matrix a).comp (matrix v) =
      matrix (fun i j => (if i = j then 1 else 0) - ∑ k, a i k * v k j) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply, lp.coeFn_sub,Pi.sub_apply,
    ContinuousLinearMap.comp_apply,matrix_apply,sub_mul, Finset.sum_sub_distrib,Finset.mul_sum,
    Finset.sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]

theorem card_finIndex : Fintype.card FinIndex = 74 := by
  simp [FinIndex, finiteNodes_check.1]

/-- An entry tolerance of 1/20000 suffices for invertibility. -/
theorem validate {σ : ℝ} (a v : FinIndex → FinIndex → ℝ)
    (hv : ∀ j, (∑ i, |v i j|) ≤ 17)
    (hr : ∀ j, (∑ i, |(if i = j then 1 else 0) - ∑ k, a i k * v k j|) ≤ 1/100)
    (ha : ∀ i j, |entry σ i j - a i j| ≤ 1/20000) : Nonempty (FiniteInverse σ) := by
  have h₁ := matrix_norm v (by norm_num) hv
  have h₂ : ‖1 - (matrix a).comp (matrix v)‖ ≤ 1/100 := by
    rw [matrix_residual]
    exact matrix_norm _ (by norm_num) hr
  have h₃ : ‖M σ - matrix a‖ ≤ 74/20000 := by
    rw [M,matrix_sub]
    apply matrix_norm _ (by norm_num)
    intro j
    refine (Finset.sum_le_sum (fun i _ => ha i j)).trans ?_
    norm_num [finiteNodes_check.1]
  apply inverse_of_residual (matrix v) h₁
  have he : 1 - (M σ).comp (matrix v) = 1 - (matrix a).comp (matrix v) -
      (M σ - matrix a).comp (matrix v) := by
    rw [ContinuousLinearMap.sub_comp]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add h₂
    (((M σ - matrix a).opNorm_comp_le _).trans
      (mul_le_mul h₃ h₁ (norm_nonneg _) (by norm_num)))).trans ?_)
  norm_num

end TriangularVortexLattices.ExactCertificates.Interpolation
