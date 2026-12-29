import ExactIntegration.HirotaRays

/-!
# Rigidity of a scaled triangular field

The affine change in the holomorphic lift contributes an explicit
Gaussian and linear factor to the physical density. A polynomial growth
bound forces this factor either to decay or to be constant.
-/

open SQ SQ.Torus Filter TriangularVortexLattices.ExactEnergy
open scoped Real Topology ComplexConjugate
noncomputable section
namespace Vortex

theorem planeDensity_scaled (v : State triTorus) (f : C(ℂ,ℂ)) {A b r c : ℂ}
    (he : ∀ x, hf f x = A * Complex.exp (b*x) * hf v.u.fn (r*x+c)) (x : ℂ) :
    planeDensity x f =
      (‖A‖^2 * Real.exp (π * ‖c‖^2)) *
        Real.exp (π * (‖r‖^2 - 1) * ‖x‖^2 + 2 * ((b + π * conj c * r) * x).re) *
          density v (r*x+c) := by
  have hv : ‖hf v.u.fn (r*x+c)‖^2 =
      density v (r*x+c) * Real.exp (π * ‖r*x+c‖^2) := by
    rw [hf, density, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
  have hsq : ‖r*x+c‖^2 = ‖r‖^2*‖x‖^2 + ‖c‖^2 + 2 * (conj c * r * x).re := by
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm,
      norm_mul,mul_pow, mul_comm (r*x) (conj c), ← mul_assoc]
  have hlin : ((b + π * conj c * r) * x).re = (b*x).re + π * (conj c * r * x).re := by
    rw [add_mul,Complex.add_re, mul_assoc (π:ℂ),mul_assoc (π:ℂ), Complex.re_ofReal_mul]
  rw [planeDensity_hf, he, norm_mul, norm_mul, Complex.norm_exp, mul_pow, mul_pow, hv, hsq, hlin,
    sq (Real.exp _), ← Real.exp_add]
  calc
    _ = ‖A‖^2 * (Real.exp ((b*x).re + (b*x).re) *
        Real.exp (π * (‖r‖^2*‖x‖^2 + ‖c‖^2 + 2 * (conj c * r * x).re)) *
        Real.exp (-π * ‖x‖^2)) * density v (r*x+c) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, mul_assoc (‖A‖^2) (Real.exp (π * ‖c‖^2)), ← Real.exp_add]
      congr 3
      ring

theorem hirota_growth (v : State triTorus) (f : C(ℂ,ℂ)) {m : ℕ} (hm : f ∈ fieldBall m)
    {A b r c : ℂ} (ha : A ≠ 0) (hr : r ≠ 0)
    (he : ∀ x, hf f x = A * Complex.exp (b*x) * hf v.u.fn (r*x+c)) :
    Tendsto (fun x => planeDensity x f) (cocompact ℂ) (𝓝 0) ∨
      ∃ K : ℝ, 0 ≤ K ∧ ‖r‖ = 1 ∧ ∀ x, planeDensity x f = K * density v (r*x+c) := by
  let K := ‖A‖^2 * Real.exp (π * ‖c‖^2)
  have hK : 0 < K := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ha)) (Real.exp_pos _)
  have hs := planeDensity_scaled v f he
  rcases Rays.rigidity hm hK hr hs with h|⟨h,hd⟩
  · left
    obtain ⟨M,hM⟩ := bounded_fn v.u
    refine hirota_decay (K := K*M^2) (d := b + π * conj c * r) h (by positivity) ?_
    intro x
    rw [hs]
    have h₁ : density v (r*x+c) ≤ M^2 * (1+‖x‖)^2 := by
      exact (pow_le_pow_left₀ (norm_nonneg _) (hM _) 2).trans
        (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by simp)))
    rw [mul_right_comm K (Real.exp _), mul_assoc K (M^2) ((1+‖x‖)^2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hK.le) (Real.exp_pos _).le
  · right
    have hsq := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left Real.pi_ne_zero)
    refine ⟨K,hK.le,by nlinarith [norm_nonneg r],fun x => ?_⟩
    rw [hs, h, hd, zero_mul, zero_mul, Complex.zero_re, mul_zero, add_zero, Real.exp_zero, mul_one]

end Vortex

