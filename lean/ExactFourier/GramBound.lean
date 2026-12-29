import Mathlib

open scoped InnerProductSpace Real

namespace Vortex

-- Symmetry makes the two square terms in the arithmetic mean bound contribute equally.
private lemma gram_row_bound {ι : Type} (S : Finset ι) (a : ι → ℝ) (g : ι → ι → ℝ)
    {A : ℝ} (hg : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ g x y)
    (hsymm : ∀ x ∈ S, ∀ y ∈ S, g x y = g y x)
    (hrow : ∀ x ∈ S, ∑ y ∈ S, g x y ≤ A) :
    ∑ x ∈ S, ∑ y ∈ S, a x * a y * g x y ≤ (∑ x ∈ S, a x ^ 2) * A := by
  have hdiag : ∑ x ∈ S, ∑ y ∈ S, a x ^ 2 * g x y ≤ (∑ x ∈ S, a x ^ 2) * A := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _)
  have hflip : (∑ x ∈ S, ∑ y ∈ S, a y ^ 2 * g x y) =
      ∑ x ∈ S, ∑ y ∈ S, a x ^ 2 * g x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    rw [hsymm y hy x hx]
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, (a x ^ 2 * g x y + a y ^ 2 * g x y) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (two_mul_le_add_sq _ _) (hg x hx y hy)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      rw [hflip, two_mul]
      exact add_le_add hdiag hdiag

-- Apply Cauchy–Schwarz on the product set; the error need not be nonnegative.
private lemma gram_error_bound {ι : Type} (S : Finset ι) (a : ι → ℝ) (e : ι → ι → ℝ)
    {B : ℝ} (hb : 0 ≤ B) (herr : ∑ x ∈ S, ∑ y ∈ S, e x y ^ 2 ≤ B ^ 2) :
    ∑ x ∈ S, ∑ y ∈ S, a x * a y * e x y ≤ (∑ x ∈ S, a x ^ 2) * B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S)
    (fun p => a p.1 * a p.2) (fun p => e p.1 p.2)
  simp only [Finset.sum_product, mul_pow] at hcs
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq (∑ x ∈ S, a x ^ 2), Finset.sum_mul_sum]
  exact hcs.trans (mul_le_mul_of_nonneg_left herr (by positivity))

/-- A finite Gram bound with a symmetric row bound and a square-summable error. -/
theorem gram_bound {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Finset ι) (u : E) (v : ι → E) (g e : ι → ι → ℝ) {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hg : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ g x y)
    (hsymm : ∀ x ∈ S, ∀ y ∈ S, g x y = g y x)
    (hbound : ∀ x ∈ S, ∀ y ∈ S, ‖⟪v x, v y⟫_ℂ‖ ≤ g x y + e x y)
    (hrow : ∀ x ∈ S, ∑ y ∈ S, g x y ≤ A)
    (herr : ∑ x ∈ S, ∑ y ∈ S, e x y ^ 2 ≤ B ^ 2) :
    ∑ x ∈ S, ‖⟪v x, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * (A + B) := by
  let a := fun x => ‖⟪v x, u⟫_ℂ‖
  let Q := ∑ x ∈ S, a x ^ 2
  let z := ∑ x ∈ S, ⟪v x, u⟫_ℂ • v x
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzu : ⟪z, u⟫_ℂ = (Q : ℂ) := by
    simp only [z, Q, a, sum_inner, inner_smul_left, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  have hz : ‖z‖ ^ 2 ≤ Q * (A + B) := by
    calc
      ‖z‖ ^ 2 = ‖⟪z, z⟫_ℂ‖ := by rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq]
      _ ≤ ∑ x ∈ S, ∑ y ∈ S, a x * a y * (g x y + e x y) := by
        unfold z
        rw [sum_inner]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
        rw [inner_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
        rw [inner_smul_left, inner_smul_right, norm_mul, Complex.norm_conj, norm_mul,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hbound x hx y hy)
          (mul_nonneg (norm_nonneg ⟪v x, u⟫_ℂ) (norm_nonneg ⟪v y, u⟫_ℂ))
      _ ≤ _ := by
        simp only [mul_add, Finset.sum_add_distrib]
        exact add_le_add (gram_row_bound S a g hg hsymm hrow) (gram_error_bound S a e hb herr)
  change Q ≤ ‖u‖ ^ 2 * (A + B)
  rcases hQ.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (sq_nonneg _) (add_nonneg ha hb)
  have hcs := norm_inner_le_norm (𝕜 := ℂ) z u
  rw [hzu, Complex.norm_of_nonneg hQ] at hcs
  apply le_of_mul_le_mul_left _ h
  calc
    Q * Q = Q ^ 2 := (sq _).symm
    _ ≤ (‖z‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ hQ hcs 2
    _ = ‖z‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
    _ ≤ Q * (A + B) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
    _ = _ := by ac_rfl

end Vortex

