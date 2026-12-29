-- Adapted for this project from Xulei Sun, square-crystal-ground-states-main (Apache-2.0).
-- Extracted and ported to Lean and Mathlib 4.36.0. See THIRD_PARTY.md.
import SQ.A.Pairing

open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace FourierTransform

set_option maxHeartbeats 950000

namespace SQ

namespace Torus

variable {T : Torus}

section P

variable {p₁ p₂ : T.Phase} (κ : ℂ)
  (hκ : ∀ m, p₂.χ m = p₁.χ m * Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)))

private theorem modulated_poisson (B : Module.Basis (Fin 2) ℝ Plane)
    (R : RadialPair) (v x : Plane) :
    ∑' l : Fin 2 → ℤ, Complex.exp (2 * π * Complex.I * (inner ℝ v (x + lvec B l) : ℝ)) *
        (R.g (‖x + lvec B l‖ ^ 2) : ℂ) =
      ((covol B)⁻¹ : ℝ) * ∑' m : Fin 2 → ℤ,
        Complex.exp (2 * π * Complex.I * (inner ℝ x (dvec B m) : ℝ)) *
          (R.f (‖dvec B m - v‖ ^ 2) : ℂ) := by
  set F : Plane → ℂ := fun y =>
    Complex.exp (2 * π * Complex.I * (inner ℝ v y : ℝ)) * (R.g (‖y‖ ^ 2) : ℂ) with hF
  have hFn : ∀ y, ‖F y‖ = |R.g (‖y‖ ^ 2)| := by
    intro y
    have h := norm_cexp_two_pi (inner ℝ v y)
    simp only [hF]
    rw [norm_mul, h, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hFc : Continuous F := by
    refine Continuous.mul ?_ R.swap.continuous_plane_f
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have hFd : QuadDecay F := by
    obtain ⟨C, hC⟩ := R.decay_g
    exact ⟨C, fun y => (hFn y).le.trans (hC _ (sq_nonneg _))⟩
  have hFF : ∀ ξ : Plane, 𝓕 F ξ = (R.f (‖ξ - v‖ ^ 2) : ℂ) := by
    intro ξ
    have h := R.swap.fourier (ξ - v)
    change 𝓕 (fun x : Plane => (R.g (‖x‖ ^ 2) : ℂ)) (ξ - v) = (R.f (‖ξ - v‖ ^ 2) : ℂ) at h
    rw [← h, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hF, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_sub_right, real_inner_comm v y]
    push_cast; ring
  have hFFd : QuadDecay (𝓕 F) := by
    obtain ⟨C, hC⟩ := R.decay_f
    have hC0 : 0 ≤ C := by
      have := (abs_nonneg _).trans (hC 0 le_rfl)
      simpa using this
    refine ⟨C * (2 * (1 + ‖v‖ ^ 2)) ^ 2, fun ξ => ?_⟩
    rw [hFF, Complex.norm_real, Real.norm_eq_abs]
    refine (hC _ (sq_nonneg _)).trans ?_
    have h1 : 1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖v‖ ^ 2) * (1 + ‖ξ - v‖ ^ 2) := by
      have h2 : ‖ξ‖ ≤ ‖ξ - v‖ + ‖v‖ := by
        have := norm_add_le (ξ - v) v
        rwa [sub_add_cancel] at this
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith [sq_nonneg (‖ξ - v‖ - ‖v‖), mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖ξ - v‖)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow] at h4
    calc C * (1 + ‖ξ‖ ^ 2) ^ 2 ≤ C * ((2 * (1 + ‖v‖ ^ 2)) ^ 2 * (1 + ‖ξ - v‖ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h4 hC0
      _ = C * (2 * (1 + ‖v‖ ^ 2)) ^ 2 * (1 + ‖ξ - v‖ ^ 2) ^ 2 := by ring
  have h := (poisson_lattice B F hFc hFd hFFd x).2.2
  simp_rw [hFF] at h
  exact h

private def dualLabel : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) where
  toFun μ := ![μ 1, -μ 0]
  invFun m := ![-m 1, m 0]
  left_inv μ := by funext i; fin_cases i <;> simp
  right_inv m := by funext i; fin_cases i <;> simp

private lemma modulated_term (T : Torus) (R : RadialPair) (k l : Fin 2 → ℤ) :
    Complex.exp (2 * π * Complex.I * (inner ℝ (toPlane (Complex.I * T.ak k))
      (toPlane κ + lvec T.B' l) : ℝ)) *
      (R.g (‖toPlane κ + lvec T.B' l‖ ^ 2) : ℂ) = (R.g (‖κ + T.ak l‖ ^ 2) : ℂ) *
      Complex.exp (2 * π * Complex.I * (crs (T.ak k) (κ + T.ak l) : ℂ)) := by
  rw [lvec_B', ← map_add, inner_toPlane, LinearIsometryEquiv.norm_map, mul_comm]

private lemma dual_displacement (T : Torus) (k m : Fin 2 → ℤ) :
    ‖toPlane (Complex.I * T.lat m) - toPlane (Complex.I * T.ak k)‖ =
      ‖T.ak (k - (T.N : ℤ) • m)‖ := by
  rw [← map_sub, LinearIsometryEquiv.norm_map, ← mul_sub, norm_mul, Complex.norm_I,
    one_mul, norm_sub_rev]
  have e : k - (T.N : ℤ) • m = k + (T.N : ℤ) • (-m) := by rw [smul_neg, sub_eq_add_neg]
  rw [e, ak_add, ak_smul_N, lat_neg, sub_eq_add_neg]

private lemma transformed_term (T : Torus) (R : RadialPair) (k μ : Fin 2 → ℤ) :
    Complex.exp (2 * π * Complex.I * (inner ℝ (toPlane κ) (dvec T.B' μ) : ℝ)) *
      (R.f (‖dvec T.B' μ - toPlane (Complex.I * T.ak k)‖ ^ 2) : ℂ) =
    Complex.exp (2 * π * Complex.I * (crs (T.lat (dualLabel μ)) κ : ℂ)) *
      (R.f (‖T.ak (k - (T.N : ℤ) • dualLabel μ)‖ ^ 2) : ℂ) := by
  have e : dvec T.B' μ = toPlane (Complex.I * T.lat (dualLabel μ)) := dvec_B' μ
  rw [e, real_inner_comm, inner_toPlane, dual_displacement]

/-- The Poisson summation used for (P). -/
lemma poisson_shift (R : RadialPair) (k : Fin 2 → ℤ) :
    ∑' l : Fin 2 → ℤ, (R.g (‖κ + T.ak l‖ ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * (crs (T.ak k) (κ + T.ak l) : ℂ)) =
      (T.N : ℂ) * ∑' m : Fin 2 → ℤ,
        Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)) *
          (R.f (‖T.ak (k - (T.N : ℤ) • m)‖ ^ 2) : ℂ) := by
  have h := modulated_poisson T.B' R (toPlane (Complex.I * T.ak k)) (toPlane κ)
  rw [tsum_congr (modulated_term κ T R k), covol_B', inv_inv, Complex.ofReal_natCast,
    tsum_congr (transformed_term κ T R k)] at h
  exact h.trans (congrArg (fun z : ℂ => (T.N : ℂ) * z)
    (dualLabel.tsum_eq (fun m =>
      Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)) *
        (R.f (‖T.ak (k - (T.N : ℤ) • m)‖ ^ 2) : ℂ))))

include hκ in
/-- **(P)**. -/
theorem identity_P (R : RadialPair) (u₁ : Sp p₁) (u₂ : Sp p₂) :
    Summable (fun k : Fin 2 → ℤ => (R.f (sk T k) : ℂ) * PA u₁ u₂ k) ∧
    Summable (fun l : Fin 2 → ℤ =>
      R.g (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2) ∧
    ∑' k : Fin 2 → ℤ, (R.f (sk T k) : ℂ) * PA u₁ u₂ k =
      ((∑' l : Fin 2 → ℤ, R.g (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2 : ℝ) : ℂ) := by
  have hN0 : (T.N : ℂ) ≠ 0 := T.N_ne
  have sf : Summable (fun k : Fin 2 → ℤ => (R.f (sk T k) : ℂ) * PA u₁ u₂ k) := by
    have h := summable_radial_ak (T := T) R.decay_f
    refine Summable.of_norm_bounded (h.norm.mul_right (ms u₁ * ms u₂)) (fun k => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (norm_PA_le _ _ _) (norm_nonneg _)
  have sg : Summable (fun l : Fin 2 → ℤ => R.g (‖κ + T.ak l‖ ^ 2)) := by
    refine (summable_lattice_decay T.B' (toPlane κ) R.decay_g).congr (fun l => ?_)
    rw [lvec_B', ← map_add, LinearIsometryEquiv.norm_map]
  -- (M)
  set c : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ := fun l k =>
    Complex.exp (2 * π * Complex.I * (crs (T.ak k) (κ + T.ak l) : ℂ)) with hc
  have hcn : ∀ l k, ‖c l k‖ = 1 := by
    intro l k
    have h := norm_cexp_two_pi (crs (T.ak k) (κ + T.ak l))
    exact h
  have M : ∀ l, (T.N : ℂ) * (A12 κ hκ u₁ u₂ l * conj (A12 κ hκ u₁ u₂ l)) =
      ∑ j : Fin 2 → Fin T.N, c l (boxZ j) * PA u₁ u₂ (boxZ j) := by
    intro l
    have h := HeisRep.mixed (N := T.N) (F := Sp p₂) T.N_pos (finrank_V_le (T := T) p₂.norm).2
      (rep p₁) (rep p₂) (W κ hκ l) (c l) (inner_W κ hκ l) (fun k x => U_W κ hκ l k x) u₁ u₂
    rw [show A12 κ hκ u₁ u₂ l = ⟪u₂, W κ hκ l u₁⟫_ℂ from rfl, h]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold PA
    rw [← A_def, ← A_def, mul_assoc]
  have hsq : ∀ l, A12 κ hκ u₁ u₂ l * conj (A12 κ hκ u₁ u₂ l) =
      ((‖A12 κ hκ u₁ u₂ l‖ ^ 2 : ℝ) : ℂ) := by
    intro l; rw [Complex.mul_conj']; push_cast; rfl
  have sA : Summable (fun l : Fin 2 → ℤ =>
      R.g (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2) := by
    have hb : ∀ l, ‖A12 κ hκ u₁ u₂ l‖ ≤ ‖u₂‖ * ‖u₁‖ := by
      intro l
      refine (norm_inner_le_norm (𝕜 := ℂ) u₂ (W κ hκ l u₁)).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_)
        (norm_nonneg _))
      have h := inner_W κ hκ l u₁ u₁
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
      have h2 : ‖W κ hκ l u₁‖ ^ 2 = ‖u₁‖ ^ 2 := by exact_mod_cast h
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
    refine Summable.of_norm_bounded (sg.norm.mul_right ((‖u₂‖ * ‖u₁‖) ^ 2)) (fun l => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖A12 κ hκ u₁ u₂ l‖)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb l) 2) (norm_nonneg _)
  refine ⟨sf, sA, ?_⟩
  have sgc : ∀ j : Fin 2 → Fin T.N, Summable (fun l : Fin 2 → ℤ =>
      (R.g (‖κ + T.ak l‖ ^ 2) : ℂ) * c l (boxZ j)) := by
    intro j
    refine Summable.of_norm (sg.norm.congr (fun l => ?_))
    rw [norm_mul, hcn, mul_one, Complex.norm_real]
  -- the right hand side
  have R1 : ((∑' l : Fin 2 → ℤ, R.g (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2 : ℝ) : ℂ) =
      (T.N : ℂ)⁻¹ * ∑ j : Fin 2 → Fin T.N, PA u₁ u₂ (boxZ j) *
        ∑' l : Fin 2 → ℤ, (R.g (‖κ + T.ak l‖ ^ 2) : ℂ) * c l (boxZ j) := by
    rw [Complex.ofReal_tsum]
    have e : ∀ l, ((R.g (‖κ + T.ak l‖ ^ 2) * ‖A12 κ hκ u₁ u₂ l‖ ^ 2 : ℝ) : ℂ) =
        (T.N : ℂ)⁻¹ * ∑ j : Fin 2 → Fin T.N, PA u₁ u₂ (boxZ j) *
          ((R.g (‖κ + T.ak l‖ ^ 2) : ℂ) * c l (boxZ j)) := by
      intro l
      have h : ((‖A12 κ hκ u₁ u₂ l‖ ^ 2 : ℝ) : ℂ) =
          (T.N : ℂ)⁻¹ * ∑ j : Fin 2 → Fin T.N, c l (boxZ j) * PA u₁ u₂ (boxZ j) := by
        rw [← M l, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul, hsq]
      rw [Complex.ofReal_mul, h, mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [tsum_congr e, tsum_mul_left, Summable.tsum_finsetSum (fun j _ => (sgc j).mul_left _)]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => tsum_mul_left)
  -- apply Poisson
  set E := boxEquiv T.N T.N_pos with hE
  have sprod : Summable (fun q : (Fin 2 → Fin T.N) × (Fin 2 → ℤ) =>
      (R.f (sk T (E q)) : ℂ) * PA u₁ u₂ (E q)) := (E.summable_iff (f := fun n =>
    (R.f (sk T n) : ℂ) * PA u₁ u₂ n)).mpr sf
  have key : ∀ (j : Fin 2 → Fin T.N) (m : Fin 2 → ℤ),
      (R.f (sk T (E (j, m))) : ℂ) * PA u₁ u₂ (E (j, m)) =
      PA u₁ u₂ (boxZ j) * (Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)) *
        (R.f (‖T.ak (boxZ j - (T.N : ℤ) • m)‖ ^ 2) : ℂ)) := by
    intro j m
    have e : E (j, m) = boxZ j + (T.N : ℤ) • (-m) := by
      show boxZ j - (T.N : ℤ) • m = _
      rw [smul_neg, sub_eq_add_neg]
    have e2 : E (j, m) = boxZ j - (T.N : ℤ) • m := rfl
    have h : PA u₁ u₂ (E (j, m)) =
        Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)) * PA u₁ u₂ (boxZ j) := by
      rw [e, PA_shift κ hκ]
      congr 2
      have h1 : crs (T.lat (-m)) κ = -crs (T.lat m) κ := by
        rw [lat_neg]; simp [crs]
      rw [h1]; push_cast; ring
    rw [h, e2, sk]
    ring
  rw [R1, ← E.tsum_eq (fun n => (R.f (sk T n) : ℂ) * PA u₁ u₂ n),
    sprod.tsum_prod' (fun j => sprod.comp_injective (i := fun m => (j, m))
      (fun a b h => (Prod.mk.inj h).2)), tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [tsum_congr (key j), tsum_mul_left]
  have h := poisson_shift (T := T) κ R (boxZ j)
  rw [show (∑' l : Fin 2 → ℤ, (R.g (‖κ + T.ak l‖ ^ 2) : ℂ) * c l (boxZ j)) =
    (T.N : ℂ) * ∑' m : Fin 2 → ℤ, Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)) *
      (R.f (‖T.ak (boxZ j - (T.N : ℤ) • m)‖ ^ 2) : ℂ) from h]
  field_simp

end P

end Torus

end SQ
