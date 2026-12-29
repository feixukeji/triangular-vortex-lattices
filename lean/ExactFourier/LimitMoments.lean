import ExactFourier.LimitEquation

/-!
# First and second moments of the limiting density

Weak convergence gives one-sided bounds for all continuous nonnegative
observables. Applying this to a family of shifted squares also recovers
the opposite bound for the first moment.
-/

open SQ SQ.Torus MeasureTheory Set Filter TriangularVortexLattices.ExactEnergy
open scoped Real Topology ENNReal

namespace Vortex
noncomputable section

set_option maxHeartbeats 450000

/-- Density sampled at a point of a physical plane field. -/
def planeDensity (x : ℂ) (f : C(ℂ,ℂ)) := ‖f x‖ ^ 2

lemma planeDensity_continuous (x : ℂ) : Continuous (planeDensity x) := by
  unfold planeDensity
  fun_prop

lemma planeDensity_nonneg (x : ℂ) : 0 ≤ planeDensity x := fun _ => sq_nonneg _

variable {T : Torus} {F : C(ℂ,ℂ) → ℝ}

lemma originLaw_integral (u : State T) (hF : Continuous F) :
    (∫ f, F f ∂(originLaw u : Measure C(ℂ,ℂ))) = ∫ p, F (originMap u p) ∂mu01 := by
  rw [originLaw_measure, integral_map (continuous_originMap u).aemeasurable hF.aestronglyMeasurable]

lemma originLaw_integrable (u : State T) (hF : Continuous F) :
    Integrable F (originLaw u : Measure C(ℂ,ℂ)) := by
  rw [originLaw_measure,integrable_map_measure hF.aestronglyMeasurable
    (continuous_originMap u).aemeasurable]
  exact integrable_mu01_real (hF.comp (continuous_originMap u))

lemma originLaw_density (u : State T) (x : ℂ) :
    (∫ f, planeDensity x f ∂(originLaw u : Measure C(ℂ,ℂ))) = 1 :=
  (originLaw_integral u (planeDensity_continuous x)).trans (origin_density_mean u x)

lemma originLaw_density_sq (u : State T) (x : ℂ) :
    (∫ f, (planeDensity x f)^2 ∂(originLaw u : Measure C(ℂ,ℂ))) = spectrum u (G 1) :=
  (originLaw_integral u (F := fun f => (planeDensity x f)^2)
    ((planeDensity_continuous x).pow 2)).trans (origin_density_secondMoment u x)

lemma originLaw_density_mul (u : State T) (x y : ℂ) :
    (∫ f, planeDensity x f * planeDensity (x+y) f ∂(originLaw u : Measure C(ℂ,ℂ))) =
      correlation u.u y :=
  (originLaw_integral u (F := fun f => planeDensity x f * planeDensity (x+y) f)
    ((planeDensity_continuous x).mul (planeDensity_continuous (x+y)))).trans
    (origin_density_correlation u x y)

variable {S : ℕ → Torus} (u : ∀ n, State (S n)) {μ : ProbabilityMeasure C(ℂ,ℂ)}

lemma originLaw_limit_liminf (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    (hc : Continuous F) (hn : 0 ≤ F) :
    (∫⁻ f, ENNReal.ofReal (F f) ∂(μ : Measure C(ℂ,ℂ))) ≤
      liminf (fun n => ENNReal.ofReal (∫ f, F f ∂(originLaw (u n) : Measure C(ℂ,ℂ)))) atTop := by
  have he (n) := ofReal_integral_eq_lintegral_ofReal (originLaw_integrable (u n) hc)
    (Eventually.of_forall hn)
  simp_rw [he]
  exact lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs := fun n => (originLaw (u n) : Measure C(ℂ,ℂ))) hc hn
    (fun _ => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ)

theorem originLaw_limit_nonnegative (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    (hc : Continuous F) (hn : 0 ≤ F) {a : ℝ}
    (ht : Tendsto (fun n => ∫ f, F f ∂(originLaw (u n) : Measure C(ℂ,ℂ))) atTop (𝓝 a)) :
    Integrable F (μ : Measure C(ℂ,ℂ)) ∧ (∫ f, F f ∂(μ : Measure C(ℂ,ℂ))) ≤ a := by
  have hl := originLaw_limit_liminf u hμ hc hn
  rw [(ENNReal.tendsto_ofReal ht).liminf_eq] at hl
  have hi := (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
    (Eventually.of_forall hn)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl)
  have ha : 0 ≤ a := ge_of_tendsto' ht (fun n => integral_nonneg hn)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),
    ENNReal.ofReal_le_ofReal_iff ha] at hl
  exact ⟨hi,hl⟩

theorem originLaw_limit_density_le (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    (x : ℂ) :
    Integrable (planeDensity x) (μ : Measure C(ℂ,ℂ)) ∧
      (∫ f, planeDensity x f ∂(μ : Measure C(ℂ,ℂ))) ≤ 1 := by
  apply originLaw_limit_nonnegative u hμ (planeDensity_continuous x) (planeDensity_nonneg x)
  simp_rw [originLaw_density]
  exact tendsto_const_nhds

variable {a : ℝ}

theorem originLaw_limit_secondMoment (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    (ha : Tendsto (fun n => spectrum (u n) (G 1)) atTop (𝓝 a)) (x : ℂ) :
    Integrable (fun f => (planeDensity x f)^2) (μ : Measure C(ℂ,ℂ)) ∧
      (∫ f, (planeDensity x f)^2 ∂(μ : Measure C(ℂ,ℂ))) ≤ a := by
  apply originLaw_limit_nonnegative u hμ (F := fun f => (planeDensity x f)^2)
    ((planeDensity_continuous x).pow 2)
    (fun _ => sq_nonneg _)
  simp_rw [originLaw_density_sq]
  exact ha

private lemma integral_shifted_sq {ν : Measure C(ℂ,ℂ)} [IsProbabilityMeasure ν]
    (h1 : Integrable F ν) (h2 : Integrable (fun f => (F f)^2) ν) (c : ℝ) :
    (∫ f, (F f - c)^2 ∂ν) = (∫ f, (F f)^2 ∂ν) - 2*c * (∫ f, F f ∂ν) + c^2 := by
  simp_rw [show ∀ f, (F f - c)^2 = (F f)^2 - 2*c*F f + c^2 by intro; ring]
  rw [integral_add (f := fun f => (F f)^2 - 2*c*F f) (h2.sub (h1.const_mul (2*c))) (integrable_const _),
    integral_sub h2 (h1.const_mul _),integral_const_mul,integral_const]
  simp

/-- No mass is lost at a point under weak convergence with bounded second moments. -/
theorem originLaw_limit_mean (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    (ha : Tendsto (fun n => spectrum (u n) (G 1)) atTop (𝓝 a)) (x : ℂ) :
    (∫ f, planeDensity x f ∂(μ : Measure C(ℂ,ℂ))) = 1 := by
  obtain ⟨hi,hle⟩ := originLaw_limit_density_le u hμ x
  obtain ⟨hi',_⟩ := originLaw_limit_secondMoment u hμ ha x
  refine le_antisymm hle ?_
  by_contra! hlt
  let c := (a+1) / (2*(1 - ∫ f, planeDensity x f ∂(μ : Measure C(ℂ,ℂ))))
  let H (f : C(ℂ,ℂ)) := (planeDensity x f - c)^2
  have hx := planeDensity_continuous x
  have ht : Tendsto (fun n => ∫ f, H f ∂(originLaw (u n) : Measure C(ℂ,ℂ)))
      atTop (𝓝 (a - 2*c*1 + c^2)) := by
    have he (n) : (∫ f, H f ∂(originLaw (u n) : Measure C(ℂ,ℂ))) =
        spectrum (u n) (G 1) - 2*c*1 + c^2 := by
      unfold H
      rw [integral_shifted_sq (originLaw_integrable _ hx)
        (originLaw_integrable _ (F := fun f => (planeDensity x f)^2) (hx.pow 2)),
        originLaw_density_sq,originLaw_density]
    simp_rw [he]
    exact (ha.sub_const _).add_const _
  have hb := (originLaw_limit_nonnegative u hμ (F := H) (by unfold H; fun_prop)
    (fun _ => sq_nonneg _) ht).2
  unfold H at hb
  rw [integral_shifted_sq hi hi'] at hb
  have he := div_mul_cancel₀ (a+1) (ne_of_gt (mul_pos two_pos (sub_pos.mpr hlt)))
  have hc : c * (2*(1 - ∫ f, planeDensity x f ∂(μ : Measure C(ℂ,ℂ)))) = a+1 := he
  have hn : 0 ≤ ∫ f, (planeDensity x f)^2 ∂(μ : Measure C(ℂ,ℂ)) :=
    integral_nonneg (fun _ => sq_nonneg _)
  linarith

end
end Vortex
