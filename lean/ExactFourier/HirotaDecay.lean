import ExactFourier.LimitMoments

/-! # Gaussian decay under polynomial and exponential factors -/
open SQ Filter
open scoped Real Topology

namespace Vortex
noncomputable section

set_option maxHeartbeats 300000

theorem hirota_decay {f : C(ℂ,ℂ)} {a K : ℝ} {d : ℂ} (ha : a < 0) (hK : 0 ≤ K)
    (h : ∀ x, planeDensity x f ≤ K * (1 + ‖x‖)^2 * Real.exp (a * ‖x‖^2 + 2 * (d*x).re)) :
    Tendsto (fun x => planeDensity x f) (cocompact ℂ) (𝓝 0) := by
  have ht : Tendsto (fun x : ℂ => ‖x‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
  have hs : Tendsto (fun x : ℂ => (K * 4) * (‖x‖ ^ 2 * Real.exp (-‖x‖)))
      (cocompact ℂ) (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).const_mul (K * 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hs (Eventually.of_forall fun x => planeDensity_nonneg x f) ?_
  filter_upwards [ht.eventually_ge_atTop 1,ht.eventually_ge_atTop ((2 * ‖d‖ + 1)/(-a))]
    with x hx hx'
  have he : a * ‖x‖^2 + 2 * (d*x).re ≤ -‖x‖ := by
    have hd := Complex.re_le_norm (d*x)
    rw [norm_mul] at hd
    have h' := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (neg_pos.mpr ha)).mp hx') (norm_nonneg x)
    nlinarith
  apply (h x).trans
  calc
    _ ≤ K * (‖x‖ + ‖x‖)^2 * Real.exp (-‖x‖) := by gcongr
    _ = (K * 4) * (‖x‖ ^ 2 * Real.exp (-‖x‖)) := by ring

lemma planeDensity_hf (f : C(ℂ,ℂ)) (x : ℂ) :
    planeDensity x f = ‖hf f x‖^2 * Real.exp (-π * ‖x‖^2) := by
  unfold planeDensity hf
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,
    sq (Real.exp _), ← Real.exp_add,mul_assoc, ← Real.exp_add,
    show π * ‖x‖ ^ 2 / 2 + π * ‖x‖ ^ 2 / 2 + -π * ‖x‖^2 = 0 by ring,
    Real.exp_zero,mul_one]

theorem hirota_affine_decay {f : C(ℂ,ℂ)} {A b p q : ℂ}
    (he : ∀ x, hf f x = A * Complex.exp (b*x) * (p*x+q)) :
    Tendsto (fun x => planeDensity x f) (cocompact ℂ) (𝓝 0) := by
  refine hirota_decay (a := -π) (K := ‖A‖^2 * (‖p‖+‖q‖)^2) (d := b)
    (by exact neg_lt_zero.mpr Real.pi_pos) (by positivity) ?_
  intro x
  have hp : ‖p*x+q‖ ≤ (‖p‖+‖q‖) * (1 + ‖x‖) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    nlinarith [norm_nonneg p,mul_nonneg (norm_nonneg q) (norm_nonneg x)]
  rw [planeDensity_hf, he, norm_mul,norm_mul,Complex.norm_exp,
    mul_pow,mul_pow,Real.exp_add, two_mul,Real.exp_add]
  calc
    _ ≤ ‖A‖ ^ 2 * Real.exp (b*x).re ^ 2 * ((‖p‖ + ‖q‖) * (1+‖x‖)) ^ 2 *
        Real.exp (-π * ‖x‖ ^ 2) := by gcongr
    _ = _ := by ring

end
end Vortex
