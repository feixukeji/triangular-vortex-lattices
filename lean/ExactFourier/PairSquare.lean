import ExactFourier.Liouville

/-!
# Sections with a double zero at a prescribed vortex

A section with magnetic multiplier squared, vanishing to order two on the
simple divisor of a one-flux wave, is proportional to its holomorphic square.
The first division extends by zero and leaves a one-flux section. The second
division and boundedness are supplied by the simple-divisor Liouville theorem.
-/

open SQ SQ.Torus Filter
open scoped Real ComplexConjugate Topology

namespace Vortex
noncomputable section

set_option maxHeartbeats 600000

/-- Holomorphic factor contributed by a magnetic translation. -/
def gauge (a z : ℂ) :=
  Complex.exp (π * conj a * z - π * (‖a‖ : ℂ) ^ 2 / 2)

lemma gauge_ne (a z : ℂ) : gauge a z ≠ 0 := Complex.exp_ne_zero _

lemma gauge_pair (a z h : ℂ) : gauge a (z + h) * gauge a (z - h) = gauge a z ^ 2 := by
  rw [sq (gauge a z)]
  unfold gauge
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

lemma hf_mag_period {u : ℂ → ℂ} {a c : ℂ} (he : magTrans a u = c • u) (z : ℂ) :
    hf u (z - a) * gauge a z = c * hf u z := by
  rw [gauge, ← hf_magTrans, he, hf_smul]

private theorem entire_div_zero {F f : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hf : Differentiable ℂ f)
    (hz : ∀ z, f z = 0 → F z = 0 ∧ deriv F z = 0 ∧ deriv f z ≠ 0) :
    Differentiable ℂ (fun z => F z / f z) := by
  intro x
  by_cases hx : f x = 0
  · obtain ⟨hfx,hfx',h₁⟩ := hz x hx
    have hd : dslope f x x ≠ 0 := by rw [dslope_same]; exact h₁
    have hF' := ((hF.analyticAt x).dslope x).differentiableAt
    have hf' := ((hf.analyticAt x).dslope x).differentiableAt
    apply (hF'.div hf' hd).congr_of_eventuallyEq
    filter_upwards [hf'.continuousAt.eventually_ne hd] with z _
    by_cases he : z = x
    · simp [he, hx, hfx, hfx', dslope_same]
    rw [Pi.div_apply, dslope_of_ne F he, dslope_of_ne f he, slope_def_field,
      slope_def_field, hfx, hx, sub_zero, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.mpr he)]
  · exact (hF x).div (hf x) hx

private lemma period_double_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h₀ : F 0 = 0) (h₁ : deriv F 0 = 0) {a c : ℂ}
    (h : ∀ z, F (z - a) * gauge a z ^ 2 = c ^ 2 * F z) :
    F (-a) = 0 ∧ deriv F (-a) = 0 := by
  have h₀' : F (-a) = 0 := by
    have he := h 0
    rw [zero_sub, h₀, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (gauge_ne _ _))
  have hg : Differentiable ℂ (fun z => gauge a z ^ 2) := by unfold gauge; fun_prop
  have hd : HasDerivAt (fun z => F (z - a)) (deriv F (0 - a) * 1) 0 :=
    HasDerivAt.comp (h := fun z => z - a) (h₂ := F) 0
      (hF _).hasDerivAt ((hasDerivAt_id' 0).sub_const a)
  have hp := hd.mul (hg 0).hasDerivAt
  change HasDerivAt (fun z => F (z - a) * gauge a z ^ 2) _ _ at hp
  rw [funext h] at hp
  have he := hp.unique ((hF 0).hasDerivAt.const_mul (c ^ 2))
  simp only [zero_sub, mul_one, h₀', zero_mul, add_zero, h₁, mul_zero] at he
  exact ⟨h₀',(mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (gauge_ne _ _))⟩

theorem pair_square {T : Torus} {u F : ℂ → ℂ} (hz : T.SimpleZeros 0 u)
    (hu : IsLLL u) (hq : QuasiPeriodic T.ω u) (hF : Differentiable ℂ F)
    (h₀ : F 0 = 0) (h₁ : deriv F 0 = 0)
    (hperiod : ∀ a c : ℂ, magTrans a u = c • u → ∀ z, F (z - a) * gauge a z ^ 2 = c ^ 2 * F z) :
    ∃ d : ℂ, ∀ z, F z = d * hf u z ^ 2 := by
  have hzero : ∀ z, hf u z = 0 → F z = 0 ∧ deriv F z = 0 ∧ deriv (hf u) z ≠ 0 := by
    intro z h
    obtain ⟨k,rfl⟩ := (hz.1 z).mp ((hf_zero_iff u z).mp h)
    obtain ⟨c,_,he⟩ := hq (-k)
    have hp := period_double_zero hF h₀ h₁ (hperiod (T.lat (-k)) c (funext he))
    rw [lat_neg, neg_neg] at hp
    have hn := hz.2 k
    rw [zero_add] at hn ⊢
    exact ⟨hp.1,hp.2,hn⟩
  let w (z : ℂ) := F z / hf u z * (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ)
  have hw : hf w = (fun z => F z / hf u z) := by
    funext z
    rw [hf]
    unfold w
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, mul_one]
  have hw' : IsLLL w := by
    change Differentiable ℂ (hf w)
    rw [hw]
    exact entire_div_zero hF hu hzero
  have hqw : QuasiPeriodic T.ω w := by
    intro k
    obtain ⟨c,hc,he⟩ := hq k
    have hc' : c ≠ 0 := by intro e; simp [e] at hc
    let a := T.lat k
    have hu' : magTrans a u = c • u := funext he
    refine ⟨c,hc,fun z => ?_⟩
    have hv : hf (magTrans a w) z = c * hf w z := by
      rw [hf_magTrans, hw]
      change F (z - a) / hf u (z - a) * gauge a z = c * (F z / hf u z)
      calc
        _ = (F (z - a) * gauge a z ^ 2) / (hf u (z - a) * gauge a z) := by
          rw [sq, ← mul_assoc, mul_div_mul_right _ _ (gauge_ne _ _), div_mul_eq_mul_div]
        _ = _ := by
          rw [hperiod _ _ hu', hf_mag_period hu', sq, mul_assoc, mul_div_assoc,
            mul_div_mul_left _ _ hc']
    apply mul_right_cancel₀ (show (Real.exp (π * ‖z‖ ^ 2 / 2) : ℂ) ≠ 0 by
      exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    rw [mul_assoc c]
    exact hv
  have hzw : ∀ z, u z = 0 → w z = 0 := by
    intro z h
    unfold w
    rw [(hf_zero_iff _ _).mpr h, div_zero, zero_mul]
  obtain ⟨d,he⟩ := hz.proportional hw' hu hqw hq hzw
  rw [he, hf_smul] at hw
  refine ⟨d,fun z => ?_⟩
  by_cases hn : hf u z = 0
  · rw [(hzero z hn).1, hn, zero_pow (by decide : 2 ≠ 0), mul_zero]
  · have hh : F z / hf u z = d * hf u z := congrFun hw.symm z
    rw [(div_eq_iff hn).mp hh, sq, mul_assoc]

end
end Vortex
