import ExactFourier.Stationarity

/-! # Local uniform convergence of correlations at preservation of the second moment -/

open SQ SQ.Torus MeasureTheory Set Filter TriangularVortexLattices.ExactEnergy
open scoped Real Topology ENNReal

namespace Vortex
noncomputable section

set_option maxHeartbeats 500000

def planeCorrelation (μ : ProbabilityMeasure C(ℂ,ℂ)) (y : ℂ) :=
  ∫ f, planeDensity 0 f * planeDensity y f ∂(μ : Measure C(ℂ,ℂ))

variable {S : ℕ → Torus} (u : ∀ n, State (S n)) {μ : ProbabilityMeasure C(ℂ,ℂ)}

private theorem originLaw_limit_lower (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    {F : C(ℂ,ℂ) → ℝ} (hc : Continuous F) (hn : 0 ≤ F)
    (hi : Integrable F (μ : Measure C(ℂ,ℂ))) {b : ℝ}
    (hb : b < ∫ f, F f ∂(μ : Measure C(ℂ,ℂ))) :
    ∀ᶠ n in atTop, b < ∫ f, F f ∂(originLaw (u n) : Measure C(ℂ,ℂ)) := by
  rcases lt_or_ge b 0 with h|h
  · exact Eventually.of_forall fun _ => h.trans_le (integral_nonneg hn)
  have ht := originLaw_limit_liminf u hμ hc hn
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)] at ht
  have hl := ((ENNReal.ofReal_lt_ofReal_iff (h.trans_lt hb)).mpr hb).trans_le ht
  filter_upwards [eventually_lt_of_lt_liminf hl] with n he
  exact lt_of_not_ge fun h' => he.not_ge (ENNReal.ofReal_le_ofReal h')

variable {a : ℝ}

theorem planeCorrelation_integrable {ν : Measure C(ℂ,ℂ)}
    (hs : ∀ x, Integrable (fun f => (planeDensity x f)^2) ν) (x y : ℂ) :
    Integrable (fun f => planeDensity x f * planeDensity y f) ν := by
  refine ((hs x).add (hs y)).mono' (((planeDensity_continuous x).mul
    (planeDensity_continuous y)).aestronglyMeasurable) ?_
  filter_upwards with f
  rw [Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (planeDensity_nonneg x f) (planeDensity_nonneg y f)),Pi.add_apply]
  nlinarith [sq_nonneg (planeDensity x f - planeDensity y f)]

private def pairResidual (y : ℂ) (f : C(ℂ,ℂ)) :=
  (planeDensity 0 f)^2 + (planeDensity y f)^2 - planeDensity 0 f * planeDensity y f

private lemma pairResidual_integrable {ν : Measure C(ℂ,ℂ)}
    (hs : ∀ x, Integrable (fun f => (planeDensity x f)^2) ν) (y : ℂ) :
    Integrable (pairResidual y) ν :=
  ((hs 0).add (hs y)).sub (planeCorrelation_integrable hs 0 y)

private lemma pairResidual_integral {ν : Measure C(ℂ,ℂ)}
    (hs : ∀ x, Integrable (fun f => (planeDensity x f)^2) ν) (y : ℂ) :
    (∫ f, pairResidual y f ∂ν) =
      (∫ f, (planeDensity 0 f)^2 ∂ν) + (∫ f, (planeDensity y f)^2 ∂ν) -
      ∫ f, planeDensity 0 f * planeDensity y f ∂ν := by
  unfold pairResidual
  rw [integral_sub (f := fun f => (planeDensity 0 f)^2 + (planeDensity y f)^2)
    ((hs 0).add (hs y)) (planeCorrelation_integrable hs 0 y),integral_add (hs 0) (hs y)]

theorem originLaw_limit_correlation (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    (ha : Tendsto (fun n => spectrum (u n) (G 1)) atTop (𝓝 a))
    (he : (∫ f, (planeDensity 0 f)^2 ∂(μ : Measure C(ℂ,ℂ))) = a) (y : ℂ) :
    Tendsto (fun n => correlation (u n).u y) atTop (𝓝 (planeCorrelation μ y)) := by
  have hi (x) := (originLaw_limit_secondMoment u hμ ha x).1
  have hxy (n) :
      (∫ f, planeDensity 0 f * planeDensity y f ∂(originLaw (u n) : Measure C(ℂ,ℂ))) =
        correlation (u n).u y := by
    simpa only [zero_add] using originLaw_density_mul (u n) 0 y
  rw [tendsto_order]
  constructor
  · intro b hb
    have ht := originLaw_limit_lower u hμ
      (F := fun f => planeDensity 0 f * planeDensity y f)
      ((planeDensity_continuous _).mul (planeDensity_continuous _))
      (fun f => mul_nonneg (planeDensity_nonneg _ f) (planeDensity_nonneg _ f))
      (planeCorrelation_integrable hi 0 y) hb
    simpa only [hxy] using ht
  · intro b hb
    let c := (b - planeCorrelation μ y)/4
    have hc : 0 < c := by unfold c; linarith
    have hr : Continuous (pairResidual y) := by
      unfold pairResidual planeDensity
      fun_prop
    have hn : 0 ≤ pairResidual y := by
      intro f
      change 0 ≤ pairResidual y f
      unfold pairResidual
      nlinarith [sq_nonneg (planeDensity 0 f - planeDensity y f)]
    have hs := originLaw_limit_stationary u hμ
    have hl : 2*a - planeCorrelation μ y - c < ∫ f, pairResidual y f ∂(μ : Measure C(ℂ,ℂ)) := by
      rw [pairResidual_integral hi,hs.secondMoment y,he,planeCorrelation]
      linarith
    have ht := originLaw_limit_lower u hμ hr hn (pairResidual_integrable hi y) hl
    filter_upwards [ht,ha.eventually (gt_mem_nhds (lt_add_of_pos_right a hc))] with n hn' hn''
    have hx (x) := originLaw_integrable (u n) (F := fun f => (planeDensity x f)^2)
      ((planeDensity_continuous x).pow 2)
    rw [pairResidual_integral hx,originLaw_density_sq,originLaw_density_sq,hxy] at hn'
    unfold c at *
    linarith

theorem originLaw_limit_locallyUniform (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    (ha : Tendsto (fun n => spectrum (u n) (G 1)) atTop (𝓝 a))
    (he : (∫ f, (planeDensity 0 f)^2 ∂(μ : Measure C(ℂ,ℂ))) = a) :
    TendstoLocallyUniformly (fun n y => correlation (u n).u y) (planeCorrelation μ) atTop := by
  have ht := originLaw_limit_correlation u hμ ha he
  obtain ⟨B,hB⟩ := ha.bddAbove_range
  let L := √(2*π) * B
  have hb : 0 ≤ B := zero_le_one.trans ((one_le_contact (u 0)).trans (hB (mem_range_self _)))
  have hL : 0 ≤ L := by unfold L; positivity
  have hc (x y : ℂ) (n : ℕ) :
      dist (correlation (u n).u x) (correlation (u n).u y) ≤ L * dist x y :=
    (correlation_lipschitz (u n) x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB (mem_range_self _)) (Real.sqrt_nonneg _)) dist_nonneg)
  have hl (x y : ℂ) : dist (planeCorrelation μ x) (planeCorrelation μ y) ≤ L * dist x y :=
    le_of_tendsto' ((ht x).dist (ht y)) (hc x y)
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  refine ⟨Metric.ball x (ε/(3*(L+1))),Metric.ball_mem_nhds _ (by positivity),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (ht x) (ε/3) (by positivity)] with n hn
  intro y hy
  rw [Metric.mem_ball,lt_div_iff₀ (by positivity : 0 < 3*(L+1))] at hy
  refine (dist_triangle _ (planeCorrelation μ x) _).trans_lt ?_
  refine (add_le_add (hl y x) (dist_triangle _ (correlation (u n).u x) _)).trans_lt ?_
  rw [dist_comm (planeCorrelation μ x)]
  have hxy := hc x y n
  rw [dist_comm x y] at hxy
  nlinarith [dist_nonneg (x := y) (y := x)]

end
end Vortex
