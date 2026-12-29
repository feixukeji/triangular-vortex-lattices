import ExactFourier.PlaneAngular

/-! # The fourth Hirota equation for limiting fields -/

open SQ SQ.Torus MeasureTheory Set Filter
open scoped Real Topology ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 450000

/-- The fourth order Hirota equation at the equianharmonic point. -/
def Hirota (F : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, F z * iteratedDeriv 4 F z - 4 * iteratedDeriv 1 F z * iteratedDeriv 3 F z +
    3 * iteratedDeriv 2 F z * iteratedDeriv 2 F z = 0

variable {F : ℂ → ℂ}

lemma hirota_iff (hd : Differentiable ℂ F) :
    Hirota F ↔ ∀ z, iteratedDeriv 4 (planePair F z) 0 = 0 := by
  have he (z : ℂ) : iteratedDeriv 4 (planePair F z) 0 =
      2 * (F z * iteratedDeriv 4 F z - 4 * iteratedDeriv 1 F z * iteratedDeriv 3 F z +
        3 * iteratedDeriv 2 F z * iteratedDeriv 2 F z) := by
    have hp : ContDiff ℂ 4 (fun x => F (z+x)) :=
      (show Differentiable ℂ _ by fun_prop).contDiff
    have hm : ContDiff ℂ 4 (fun x => F (z-x)) :=
      (show Differentiable ℂ _ by fun_prop).contDiff
    unfold planePair
    rw [iteratedDeriv_fun_mul hp.contDiffAt hm.contDiffAt]
    norm_num [Finset.sum_range_succ,iteratedDeriv_comp_const_add,iteratedDeriv_comp_const_sub,
      smul_eq_mul,Nat.choose,iteratedDeriv_zero]
    ring
  simp only [Hirota, he, mul_eq_zero, or_iff_right (two_ne_zero : (2:ℂ) ≠ 0)]

theorem Hirota.triangular {T : Torus} (u : State T) (hu : Triangular u) :
    Hirota (hf u.u.fn) :=
  (hirota_iff u.u.isLLL).mpr fun z => relPair_triangular_vanish u hu z 0

theorem originLaw_limit_hirota {S : ℕ → Torus} (u : ∀ n, State (S n))
    {μ : ProbabilityMeasure C(ℂ,ℂ)}
    (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    (hB : Tendsto (fun n => B (u n) 4) atTop (𝓝 0)) :
    ∀ᵐ (f : C(ℂ,ℂ)) ∂(μ : Measure C(ℂ,ℂ)), Hirota (hf f) := by
  have h (z : ℂ) : {f : C(ℂ,ℂ) | planeAngular 4 z f = 0} ∈ ae (μ : Measure C(ℂ,ℂ)) := by
    have hn : 0 ≤ fun f : C(ℂ,ℂ) => planeAngular 4 z f := fun f => planeAngular_nonneg _ _ _
    have ht : Tendsto (fun n => ∫ f : C(ℂ,ℂ), planeAngular 4 z f
        ∂(originLaw (u n) : Measure C(ℂ,ℂ))) atTop (𝓝 0) := by
      simp_rw [originLaw_angular]
      simpa only [zero_div] using hB.div_const (((4 : ℕ).factorial : ℝ) * (1/(2*π))^4)
    obtain ⟨hi,he⟩ := originLaw_limit_nonnegative u hμ (planeAngular_continuous _ _) hn ht
    exact (integral_eq_zero_iff_of_nonneg hn hi).mp (he.antisymm (integral_nonneg hn))
  have hs : ∀ᵐ f ∂(μ : Measure C(ℂ,ℂ)), f ∈ (μ : Measure C(ℂ,ℂ)).support :=
    Measure.support_mem_ae
  filter_upwards [hs,originLaw_limit_fieldBall u hμ] with f hs' hf'
  obtain ⟨m,hm⟩ := hf'
  apply (hirota_iff hm.1).mpr
  intro z
  have ha : planeAngular 4 z f = 0 :=
    Measure.support_subset_of_isClosed
      (isClosed_eq (planeAngular_continuous 4 z) continuous_const) (h z) hs'
  rw [planeAngular_eq hm.1,mul_eq_zero,or_iff_right (Real.exp_pos _).ne',sq_eq_zero_iff,
    norm_eq_zero,div_eq_zero_iff,or_iff_left (by norm_num [Nat.factorial])] at ha
  exact ha

end
end Vortex
