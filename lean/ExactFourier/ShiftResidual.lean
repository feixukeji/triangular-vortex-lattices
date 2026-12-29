import ExactFourier.Interlaced
import Mathlib

/-! # Residual matrix coefficients for two shifts (Yu, §8.3) -/

open SQ SQ.Torus
open scoped InnerProductSpace Real ComplexConjugate

namespace Vortex.Rigidity

/-- Choose the phase of the overlap, with phase `1` at zero. -/
private lemma residual_phase {T : Torus} (u : State T) (a : Label) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖(rep u.phase).U a u.u - c • u.u‖ ^ 2 ≤ 2 * (1 - q u a) := by
  let c := Complex.exp ((A u.u a).arg * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he : conj c * A u.u a = (‖A u.u a‖ : ℂ) := by
    rw [← Complex.inv_eq_conj hc, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _), mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  have ha : ‖A u.u a‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).mp (q_bounds u a).2
  refine ⟨c, hc, ?_⟩
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), norm_smul, hc, u.unit, (rep u.phase).norm_U,
    u.unit, inner_smul_left, ← A_def, he]
  change (1 * 1) ^ 2 - 2 * ‖A u.u a‖ + 1 ^ 2 ≤ 2 * (1 - ‖A u.u a‖ ^ 2)
  linarith only [mul_le_of_le_one_right (norm_nonneg (A u.u a)) ha]

private lemma residual_coeff_bound {c χ R z₀ z₁ z₂ : ℂ} (hc : ‖c‖ = 1) (hχ : ‖χ‖ = 1)
    (he : R = χ * z₂ - c * (1 + χ) * z₁ + c ^ 2 * z₀) :
    ‖z₀‖ ^ 2 ≤ 3 * (‖R‖ ^ 2 + 4 * ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
  have hχ' : ‖1 + χ‖ ≤ 2 := by
    simpa only [norm_one, hχ, one_add_one_eq_two] using norm_add_le (1 : ℂ) χ
  have h : ‖z₀‖ ≤ ‖R‖ + 2 * ‖z₁‖ + ‖z₂‖ := by
    calc
      ‖z₀‖ = ‖c ^ 2 * z₀‖ := by rw [norm_mul, norm_pow, hc, one_pow, one_mul]
      _ = ‖R + c * (1 + χ) * z₁ - χ * z₂‖ := by rw [he]; congr 1; ring
      _ ≤ ‖R‖ + ‖c * (1 + χ) * z₁‖ + ‖χ * z₂‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by
        simp only [norm_mul, hc, hχ, one_mul]
        gcongr
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  linarith only [sq_nonneg (‖R‖ - 2 * ‖z₁‖), sq_nonneg (‖R‖ - ‖z₂‖),
    sq_nonneg (2 * ‖z₁‖ - ‖z₂‖)]

-- Use the same inner product instance as `A_def` and `HeisRep.inner_U_right`.
attribute [local instance high] InnerProductSpace.toInner

/-- The forward and adjoint residuals control the original coefficient by
two shifts, and the forward residual's autocorrelation by one shift. -/
theorem shift_residual {T : Torus} (u : State T) (a : Label) :
    ∃ f g : Sp u.phase, ‖f‖ ^ 2 ≤ 2 * (1 - q u a) ∧ ‖g‖ ^ 2 ≤ 2 * (1 - q u a) ∧
      (∀ x : Label, q u x ≤ 3 * (‖⟪g, (rep u.phase).U x f⟫_ℂ‖ ^ 2 +
        4 * q u (x+a) + q u (x+a+a))) ∧
      (∀ x : Label, ‖⟪f, (rep u.phase).U x f⟫_ℂ‖ ^ 2 ≤
        2 * (‖⟪f, (rep u.phase).U x u.u⟫_ℂ‖ ^ 2 + ‖⟪f, (rep u.phase).U (x+a) u.u⟫_ℂ‖ ^ 2)) := by
  obtain ⟨c, hc, hf⟩ := residual_phase u a
  let f := (rep u.phase).U a u.u - c • u.u
  let g := (rep u.phase).U (-a) u.u - conj c • u.u
  have hg : ‖g‖ = ‖f‖ := by
    have he : c • g = -((rep u.phase).U (-a) f) := by
      dsimp only [f, g]
      rw [smul_sub, smul_smul, Complex.mul_conj', hc, map_sub, (rep u.phase).U_neg_U,
        map_smul, neg_sub]
      simp
    simpa only [norm_smul, hc, one_mul, norm_neg, (rep u.phase).norm_U] using congrArg norm he
  have shift (x : Label) (v w : Sp u.phase) :
      ‖⟪v, (rep u.phase).U x ((rep u.phase).U a w)⟫_ℂ‖ =
        ‖⟪v, (rep u.phase).U (x+a) w⟫_ℂ‖ := by
    rw [(rep u.phase).U_mul, inner_smul_right, norm_mul, norm_ph, one_mul]
  refine ⟨f, g, hf, by rw [hg]; exact hf, ?_, ?_⟩
  · intro x
    let χ := ph T.N (2 * det2 a x)
    let z₁ := ⟪u.u, (rep u.phase).U x ((rep u.phase).U a u.u)⟫_ℂ
    let z₂ := ⟪u.u, (rep u.phase).U x ((rep u.phase).U a ((rep u.phase).U a u.u))⟫_ℂ
    have he : ⟪g, (rep u.phase).U x f⟫_ℂ =
        χ * z₂ - c * (1 + χ) * z₁ + c ^ 2 * A u.u x := by
      dsimp only [g]
      rw [inner_sub_left, inner_smul_left, Complex.conj_conj, ← (rep u.phase).inner_U_right a,
        (rep u.phase).U_comm a x, inner_smul_right]
      simp only [f, χ, z₁, z₂, A_def, map_sub, map_smul, inner_sub_right, inner_smul_right]
      ring
    have hχ : ‖χ‖ = 1 := norm_ph _ _
    simpa only [q, A_def, z₁, z₂, shift] using residual_coeff_bound hc hχ he
  · intro x
    dsimp only [f]
    rw [map_sub, map_smul, inner_sub_right, inner_smul_right, norm_sub_rev]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    rw [norm_mul, hc, one_mul, shift]
    exact add_sq_le

end Vortex.Rigidity

