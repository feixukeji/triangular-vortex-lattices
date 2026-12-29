import ExactFourier.PlaneAngular

/-!
# The strict two-particle bound

A periodic nonnegative angular weight with zero average vanishes identically.
Vanishing of the second weight would make the logarithmic derivative of the
holomorphic lift locally constant. Analytic continuation and the magnetic
translation law contradict this for every nonzero period.
-/

open SQ SQ.Torus Filter Set
open scoped Real Topology ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 600000

variable {T : Torus}

private theorem cellAvg_pos_of_periodic {f : ℂ → ℝ} (hc : Continuous f)
    (h₀ : ∀ z, 0 ≤ f z) (hp : ∀ k z, f (z-T.lat k) = f z)
    {z : ℂ} (hz : 0 < f z) : 0 < cellAvg T.ω f := by
  have he : cellAvg T.ω (fun x => f (x+z)) = cellAvg T.ω f := by
    apply Complex.ofReal_injective
    rw [← avg_ofReal,← avg_ofReal]
    exact avg_translate (T := T) (F := fun x => (f x : ℂ))
      (fun k w => congrArg Complex.ofReal (hp k w)) z
  rw [← he]
  let H (s t : ℝ) := f ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1 + z)
  have hH : Continuous (Function.uncurry H) := hc.comp (by fun_prop)
  have hI : Continuous (fun s => ∫ t in (0 : ℝ)..1, H s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH 0 1
  refine intervalIntegral.integral_pos zero_lt_one hI.continuousOn
    (fun s _ => intervalIntegral.integral_nonneg zero_le_one (fun _ _ => h₀ _))
    ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
  refine intervalIntegral.integral_pos zero_lt_one
    (hH.comp (Continuous.prodMk_right 0)).continuousOn
    (fun _ _ => h₀ _) ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
  simpa [Function.uncurry,H] using hz

/-- A mode is missing exactly when its relative derivative vanishes
at every center of the pair. -/
theorem B_eq_zero_iff_deriv (u : State T) (j : ℕ) :
    B u j = 0 ↔ ∀ z, iteratedDeriv j (relPair u z) 0 = 0 := by
  rw [B_eq_relativeMass]
  refine ⟨fun h z => ?_,relativeMass_zero_of_deriv u⟩
  by_contra hn
  have hw : 0 < relativeWeight u j z := by
    refine mul_pos (Real.exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr ?_))
    exact div_ne_zero hn (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have hp := cellAvg_pos_of_periodic (relativeWeight_continuous u j)
    (relativeWeight_nonneg u j) (relativeWeight_periodic u j) hw
  exact (mul_pos (by positivity : 0 < (j.factorial : ℝ) * (1/(2*π))^j) hp).ne' h

private theorem second_pair_deriv {F : ℂ → ℂ} (hd : Differentiable ℂ F) (z : ℂ) :
    iteratedDeriv 2 (planePair F z) 0 =
      2 * (deriv (deriv F) z * F z - deriv F z * deriv F z) := by
  have hp : ContDiff ℂ 2 (fun x => F (z+x)) :=
    (show Differentiable ℂ _ by fun_prop).contDiff
  have hm : ContDiff ℂ 2 (fun x => F (z-x)) :=
    (show Differentiable ℂ _ by fun_prop).contDiff
  unfold planePair
  rw [iteratedDeriv_fun_mul hp.contDiffAt hm.contDiffAt]
  norm_num [Finset.sum_range_succ,iteratedDeriv_comp_const_add,iteratedDeriv_comp_const_sub,
    smul_eq_mul,Nat.choose,iteratedDeriv_zero,iteratedDeriv_one,
    show iteratedDeriv 2 F = deriv (deriv F) by rw [show (2:ℕ)=1+1 from rfl,
      iteratedDeriv_succ,iteratedDeriv_one]]
  ring

private theorem constant_log_deriv {F : ℂ → ℂ} (hd : Differentiable ℂ F)
    {w : ℂ} (hw : F w ≠ 0) (hz : ∀ z, iteratedDeriv 2 (planePair F z) 0 = 0) :
    ∃ c : ℂ, ∀ z, deriv F z = c * F z := by
  have hd' : Differentiable ℂ (deriv F) := hd.deriv
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hd.continuous.continuousAt.eventually_ne hw)
  let d (z : ℂ) := deriv F z / F z
  have hh (z : ℂ) (h : z ∈ Metric.ball w r) : HasDerivAt d 0 z := by
    have hm := hz z
    rw [second_pair_deriv hd, mul_eq_zero, or_iff_right two_ne_zero] at hm
    apply ((hd' z).hasDerivAt.div (hd z).hasDerivAt (hball h)).congr_deriv
    rw [hm,zero_div]
  obtain ⟨c,hc⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball w r).isPreconnected
    (f := d) (fun z h => (hh z h).differentiableAt.differentiableWithinAt)
    (fun {z} h => (hh z h).deriv)
  have he : deriv F =ᶠ[𝓝 w] fun z => c * F z := by
    filter_upwards [Metric.ball_mem_nhds w hr] with z h
    exact (div_eq_iff (hball h)).mp (hc z h)
  have ha : AnalyticOnNhd ℂ (deriv F) univ := fun z _ => hd'.analyticAt z
  have hb : AnalyticOnNhd ℂ (fun z => c * F z) univ :=
    fun z _ => (hd.const_mul c).analyticAt z
  exact ⟨c,congrFun (ha.eq_of_eventuallyEq hb he)⟩

private theorem log_deriv_shift {f : ℂ → ℂ} (hd : IsLLL f)
    {a b c w : ℂ} (ha : a ≠ 0) (hw : hf f w ≠ 0) (hp : magTrans a f = b • f)
    (hc : ∀ z, deriv (hf f) z = c * hf f z) : False := by
  let z := a + w
  have hF : Differentiable ℂ (hf f) := hd
  have hf' : HasDerivAt (fun x : ℂ => hf f (x - a)) (deriv (hf f) (z - a) * 1) z :=
    HasDerivAt.comp z (h := fun x : ℂ => x - a) (h₂ := hf f)
      (hF _).hasDerivAt ((hasDerivAt_id' z).sub_const a)
  have hg : HasDerivAt (gauge a) (gauge a z * (π * conj a * 1)) z :=
    (((hasDerivAt_id' z).const_mul (π * conj a)).sub_const (π * (‖a‖ : ℂ) ^ 2 / 2)).cexp
  have he := (hf'.mul hg).deriv
  rw [Pi.mul_def,show (fun x => hf f (x-a) * gauge a x) = fun x => b * hf f x
      from funext (hf_mag_period hp), ((hF z).hasDerivAt.const_mul b).deriv,hc,hc] at he
  have hh := hf_mag_period hp z
  have hn : hf f (z-a) ≠ 0 := by simpa [z] using hw
  apply mul_ne_zero (mul_ne_zero hn (gauge_ne a z))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') (show conj a ≠ 0 by simpa using ha))
  linear_combination -he - c * hh

/-- Every nonzero normalized magnetic cell has positive second angular mass. -/
theorem B_two_pos (u : State T) : 0 < B u 2 := by
  refine lt_of_le_of_ne (B_nonneg u 2) ?_
  intro h
  obtain ⟨w,hw⟩ : ∃ w, hf u.u.fn w ≠ 0 := by
    by_contra! hn
    have hz : ∀ w, u.u.fn w = 0 := fun w => (hf_zero_iff _ _).mp (hn w)
    have hm := u.admissible.2.2
    simp [mass,cellAvg,hz] at hm
  obtain ⟨c,hc⟩ := constant_log_deriv (F := hf u.u.fn) u.u.isLLL hw
    ((B_eq_zero_iff_deriv u 2).mp h.symm)
  let k : Label := ![1,0]
  have ha : T.lat k ≠ 0 := by simpa [k,lat,clat] using T.ω.ne_zero 0
  exact log_deriv_shift u.u.isLLL ha hw ((u.u : T.V u.phase.χ).property.2 k) hc

/-- Strict form of the Gaussian bound in §4.2, from modes zero and two. -/
theorem gaussian_spectrum_strict (u : State T) {σ : ℝ} (hσ : 1 < σ) :
    2 / (1+σ) * spectrum u (G 1) < spectrum u (G σ) := by
  let t := (σ-1)/(σ+1)
  have hs : 0 < σ+1 := by linarith
  have ht : 0 < t := div_pos (by linarith) hs
  have ht' : t < 1 := (div_lt_one hs).mpr (by linarith)
  have he : (1+t)/(1-t) = σ := by
    rw [div_eq_iff (sub_pos.mpr ht').ne']
    unfold t
    field_simp
    ring
  have hsum := laguerre_spectrum u ht ht'
  have hh := hsum.summable.sum_le_tsum ({0,2} : Finset ℕ)
    (fun j _ => mul_nonneg (B_nonneg u j) (pow_nonneg ht.le j))
  rw [hsum.tsum_eq,he] at hh
  norm_num [B_zero] at hh
  have hl : spectrum u (G 1) < (1-t)⁻¹ * spectrum u (G σ) :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (B_two_pos u) (pow_pos ht 2))) hh
  have ht₂ : 2 / (1+σ) = 1-t := by
    rw [add_comm 1]
    unfold t
    field_simp
    ring
  rw [ht₂]
  exact (lt_inv_mul_iff₀ (sub_pos.mpr ht')).mp hl

end
end Vortex
