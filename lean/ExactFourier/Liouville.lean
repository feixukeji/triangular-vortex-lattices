import ExactFourier.Vortices
import ExactFourier.Transfer
import Mathlib.Analysis.Complex.Liouville

/-!
# Rigidity from the zero divisor

If two magnetic-periodic LLL waves share a period cell and the numerator
vanishes at each simple zero of the denominator, then the quotient extends
holomorphically. Periodicity of its norm forces it to be constant.
-/

open Set Filter Topology Complex
open scoped Real

namespace SQ

noncomputable section

private def extQuot (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if g z = 0 then deriv f z / deriv g z else f z / g z

private lemma dslope_punctured {g : ℂ → ℂ} {x : ℂ}
    (hg : Differentiable ℂ g) (hg₀ : g x = 0) (h' : deriv g x ≠ 0) :
    ∀ᶠ z in 𝓝[≠] x, g z ≠ 0 := by
  have hd : dslope g x x ≠ 0 := by rw [dslope_same]; exact h'
  have hh := (continuousAt_dslope_same.mpr (hg x)).eventually_ne hd
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzx
  have he := sub_smul_dslope g x z
  rw [hg₀, sub_zero, smul_eq_mul] at he
  rw [← he]
  exact mul_ne_zero (sub_ne_zero.mpr hzx) hz

private lemma extQuot_entire {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hz : ∀ z, g z = 0 → f z = 0 ∧ deriv g z ≠ 0) : Differentiable ℂ (extQuot f g) := by
  intro x
  by_cases hx : g x = 0
  · obtain ⟨hfx,hgx⟩ := hz x hx
    have hd : dslope g x x ≠ 0 := by rw [dslope_same]; exact hgx
    have hf' := ((hf.analyticAt x).dslope x).differentiableAt
    have hg' := ((hg.analyticAt x).dslope x).differentiableAt
    apply (hf'.div hg' hd).congr_of_eventuallyEq
    filter_upwards [hg'.continuousAt.eventually_ne hd] with z hg'
    by_cases he : z = x
    · simp [he, extQuot, hx, dslope_same]
    have hne : g z ≠ 0 := by
      rw [dslope_of_ne g he, slope_def_field, hx, sub_zero] at hg'
      intro h
      simp [h] at hg'
    rw [extQuot, ite_eq_right hne, Pi.div_apply, dslope_of_ne f he,
      dslope_of_ne g he, slope_def_field, slope_def_field, hfx, hx, sub_zero, sub_zero,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr he)]
  · apply ((hf x).div (hg x) hx).congr_of_eventuallyEq
    filter_upwards [(hg x).continuousAt.eventually_ne hx] with z he
    simp [extQuot, he]

lemma hf_zero_iff (u : ℂ → ℂ) (z : ℂ) : hf u z = 0 ↔ u z = 0 := by
  rw [hf, mul_eq_zero, or_iff_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

namespace Torus

variable {T S : Torus} {u v : ℂ → ℂ} {c : ℂ}

lemma quasiPeriodic_norm (hu : QuasiPeriodic T.ω u) (k : Fin 2 → ℤ) (z : ℂ) :
    ‖u (z - T.lat k)‖ = ‖u z‖ := by
  obtain ⟨d,hd,he⟩ := hu k
  rw [← norm_magTrans, lat, he, norm_mul, hd, one_mul]

/-- The zero lattice contains every period of a wave having that zero lattice. -/
lemma SimpleZeros.subperiod (h : S.SimpleZeros c u) (hu : QuasiPeriodic T.ω u) :
    T.Subperiod S := by
  have hc : u c = 0 := (h.1 c).mpr ⟨0, by rw [lat_zero, add_zero]⟩
  intro k
  have h₁ := quasiPeriodic_norm hu (-k) c
  rw [lat_neg, sub_neg_eq_add, hc, norm_zero, norm_eq_zero] at h₁
  obtain ⟨j,hj⟩ := (h.1 _).mp h₁
  exact ⟨j, add_left_cancel hj⟩

private lemma bounded_ext {F : ℂ → ℂ} (hF : Continuous F) (hv : IsLLL v)
    (hs : ∀ z, v z = 0 → deriv (hf v) z ≠ 0)
    (hp : ∀ k z, v z ≠ 0 → ‖F (z - T.lat k)‖ = ‖F z‖) :
    Bornology.IsBounded (range F) := by
  let point (x : ℝ × ℝ) := (x.1 : ℂ) * T.ω 0 + (x.2 : ℂ) * T.ω 1
  have hc : Continuous (F ∘ point) := hF.comp (by unfold point; fun_prop)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  have hbound : ∀ z, v z ≠ 0 → ‖F z‖ ≤ C := by
    intro z hz
    obtain ⟨α,β,h⟩ := T.coords z
    have he : z - T.lat ![⌊α⌋,⌊β⌋] = point (Int.fract α, Int.fract β) := by
      rw [h]
      simp only [point, lat, clat, Int.fract, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring
    rw [← hp ![⌊α⌋,⌊β⌋] z hz, he]
    exact hC _ ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨z, rfl⟩
  by_cases hz : v z = 0
  · have hd : Differentiable ℂ (hf v) := hv
    apply le_of_tendsto (hF.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))).norm
    filter_upwards [dslope_punctured hd ((hf_zero_iff v z).mpr hz) (hs z hz)] with w hw
    exact hbound w (mt (hf_zero_iff v w).mpr hw)
  · exact hbound z hz

/-- A one-flux divisor already forces scalar proportionality on every compatible
larger cell. The numerator may have additional zeros in the hypotheses. -/
theorem SimpleZeros.proportional (h : S.SimpleZeros c v) (hu : IsLLL u) (hv : IsLLL v)
    (hqu : QuasiPeriodic T.ω u) (hqv : QuasiPeriodic T.ω v)
    (hz : ∀ z, v z = 0 → u z = 0) : ∃ d : ℂ, u = d • v := by
  have hs : ∀ z, v z = 0 → deriv (hf v) z ≠ 0 := by
    intro z he
    obtain ⟨k,rfl⟩ := (h.1 z).mp he
    exact h.2 k
  have hd : Differentiable ℂ (extQuot (hf u) (hf v)) := by
    apply extQuot_entire hu hv
    intro z he
    have h₀ := (hf_zero_iff v z).mp he
    exact ⟨(hf_zero_iff u z).mpr (hz z h₀), hs z h₀⟩
  have he : ∀ z, v z ≠ 0 → extQuot (hf u) (hf v) z = u z / v z := by
    intro z h₀
    rw [extQuot, ite_eq_right (mt (hf_zero_iff v z).mp h₀), hf, hf,
      mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  have hb : Bornology.IsBounded (range (extQuot (hf u) (hf v))) := by
    apply bounded_ext (T := T) hd.continuous hv hs
    intro k z h₀
    have h₁ : v (z - T.lat k) ≠ 0 := by
      rw [← norm_ne_zero_iff, quasiPeriodic_norm hqv]
      exact norm_ne_zero_iff.mpr h₀
    rw [he _ h₁, he _ h₀, norm_div, norm_div, quasiPeriodic_norm hqu,
      quasiPeriodic_norm hqv]
  obtain ⟨d,hd'⟩ := hd.exists_eq_const_of_bounded hb
  refine ⟨d, funext fun z => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hn : v z = 0
  · rw [hz z hn, hn, mul_zero]
  · apply (div_eq_iff hn).mp
    rw [← he z hn, hd']
    rfl

end Torus
end
end SQ
