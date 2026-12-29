import ExactFourier.LimitMoments
import ExactFourier.Vanishing

/-!
# Angular coefficients of limiting fields

An angular coefficient on a fixed circle is a continuous observable for the
compact-open topology, including on fields outside the Landau level. For an
entire lift this observable recovers a Taylor coefficient. Its norm transforms
covariantly under magnetic recentering.
-/

open SQ SQ.Torus MeasureTheory Set Filter
open scoped Real Topology ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 550000

def planePair (F : ℂ → ℂ) (z h : ℂ) := F (z+h) * F (z-h)

def planeAngular (j : ℕ) (z : ℂ) (f : ℂ → ℂ) : ℝ :=
  Real.exp (-2 * π * ‖z‖ ^ 2) *
    ‖(∫ θ in (0 : ℝ)..(2 * π), planePair (hf f) z (Complex.exp (θ * Complex.I)) *
          conj (Complex.exp (θ * Complex.I) ^ j)) / ((2 * π : ℝ) : ℂ)‖ ^ 2

theorem planeAngular_nonneg (j : ℕ) (z : ℂ) (f : ℂ → ℂ) : 0 ≤ planeAngular j z f :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem planeAngular_continuous (j : ℕ) (z : ℂ) :
    Continuous (fun f : C(ℂ,ℂ) => planeAngular j z f) := by
  let F (f : C(ℂ,ℂ)) (θ : ℝ) := planePair (hf f) z (Complex.exp (θ * Complex.I)) *
    conj (Complex.exp (θ * Complex.I) ^ j)
  have h : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F planePair hf
    fun_prop
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h 0 (2 * π)
  exact continuous_const.mul ((hi.div_const _).norm.pow 2)

theorem planeAngular_eq {f : ℂ → ℂ} (hu : IsLLL f) (j : ℕ) (z : ℂ) :
    planeAngular j z f = Real.exp (-2 * π * ‖z‖ ^ 2) *
      ‖iteratedDeriv j (planePair (hf f) z) 0 / (j.factorial : ℂ)‖ ^ 2 := by
  have hh : Differentiable ℂ (hf f) := hu
  have hd : Differentiable ℂ (planePair (hf f) z) := by unfold planePair; fun_prop
  rw [planeAngular,entire_circle_coeff hd,mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')]

theorem planeAngular_smul (j : ℕ) (z : ℂ) {c : ℂ} (hc : ‖c‖ = 1) (f : ℂ → ℂ) :
    planeAngular j z (c • f) = planeAngular j z f := by
  have he (x : ℂ) : planePair (hf (c • f)) z x = c^2 * planePair (hf f) z x := by
    rw [hf_smul]
    unfold planePair
    ring
  unfold planeAngular
  simp_rw [he,mul_assoc (c^2)]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc, norm_mul,norm_pow,hc,one_pow,one_mul]

theorem planeAngular_magTrans (j : ℕ) (a z : ℂ) (f : ℂ → ℂ) :
    planeAngular j z (magTrans a f) = planeAngular j (z-a) f := by
  have he (x : ℂ) : planePair (hf (magTrans a f)) z x =
      gauge a z ^ 2 * planePair (hf f) (z-a) x := by
    rw [planePair,planePair,hf_magTrans,hf_magTrans,← gauge_pair a z x,
      show z+x-a=z-a+x by ring,show z-x-a=z-a-x by ring]
    unfold gauge
    ring
  have hnorm : Real.exp (-2*π*‖z‖^2) * (‖gauge a z‖^2)^2 =
      Real.exp (-2*π*‖z-a‖^2) := by
    rw [gauge,Complex.norm_exp,sq (Real.exp _), ← Real.exp_add,sq (Real.exp _),
      ← Real.exp_add,← Real.exp_add,norm_sq_sub, mul_assoc (π : ℂ) (conj a)]
    simp only [Complex.sub_re,Complex.div_ofNat_re,Complex.re_ofReal_mul,
      ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
    congr 1
    ring
  unfold planeAngular
  simp_rw [he,mul_assoc (gauge a z ^ 2)]
  rw [intervalIntegral.integral_const_mul,mul_div_assoc,norm_mul,norm_pow,mul_pow,
    ← mul_assoc,hnorm]

variable {T : Torus}

lemma planeAngular_origin (u : State T) (j : ℕ) (z : ℂ) (p : ℝ × ℝ) :
    planeAngular j z (originMap u p) = relativeWeight u j (originPoint T p + z) := by
  change planeAngular j z (magTrans _ _) = _
  rw [planeAngular_magTrans,sub_neg_eq_add,add_comm,planeAngular_eq u.u.isLLL]
  rfl

theorem relativeWeight_periodic (u : State T) (j : ℕ) (k : Label) (z : ℂ) :
    relativeWeight u j (z-T.lat k) = relativeWeight u j z := by
  have he : ∀ x, planeAngular j x u.u.fn = relativeWeight u j x :=
    fun x => planeAngular_eq u.u.isLLL j x
  have hu : magTrans (T.lat k) u.u.fn = u.phase.χ k • u.u.fn :=
    (u.u : T.V u.phase.χ).property.2 k
  rw [← he,← he,← planeAngular_magTrans,hu,planeAngular_smul j z (u.phase.norm k)]

theorem originLaw_angular (u : State T) (j : ℕ) (z : ℂ) :
    (∫ f : C(ℂ,ℂ), planeAngular j z f ∂(originLaw u : Measure C(ℂ,ℂ))) =
      B u j / ((j.factorial : ℝ) * (1/(2*π))^j) := by
  rw [originLaw_integral u (planeAngular_continuous _ _),B_eq_relativeMass,relativeMass,
    mul_div_cancel_left₀ _ (by positivity)]
  simp_rw [planeAngular_origin]
  exact uniform_origin_translate T (relativeWeight_continuous _ _) (relativeWeight_periodic _ _) z

end
end Vortex
