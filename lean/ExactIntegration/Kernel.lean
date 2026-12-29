module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Dipolar multiplier

The scaled complementary error function is defined by its shifted half-Gaussian
integral. All comparisons below are for Lebesgue integrals over the full half-line.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace Vortex

/-- The scaled complementary error function in its Laplace integral form. -/
def erfcx (x : ℝ) : ℝ :=
  2 / Real.sqrt Real.pi * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(y ^ 2) - 2 * x * y)

/-- The dipolar Fourier multiplier at thickness `a` and radius `r`. -/
def F (a r : ℝ) : ℝ := r * erfcx (a * r)

/-- The standard complementary error function, normalized as a Gaussian tail. -/
def erfc (x : ℝ) : ℝ :=
  2 / Real.sqrt Real.pi * ∫ t in Set.Ioi x, Real.exp (-(t ^ 2))

private theorem kernel_shift (x y : ℝ) :
    exp (-(y ^ 2) - 2 * x * y) = exp (x ^ 2) * exp (-((y + x) ^ 2)) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem integrable_gaussian : Integrable (fun t : ℝ ↦ exp (-(t ^ 2))) := by
  simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)

theorem integrable_erfcx_kernel (x : ℝ) :
    Integrable (fun y : ℝ ↦ exp (-(y ^ 2) - 2 * x * y)) := by
  simp_rw [kernel_shift]
  exact (integrable_gaussian.comp_add_right x).const_mul _

/-- Completing the square identifies the Laplace representation with the usual
scaled complementary error function. -/
theorem erfcx_eq_exp_mul_erfc (x : ℝ) : erfcx x = exp (x ^ 2) * erfc x := by
  have hshift : (∫ y in Ioi (0 : ℝ), exp (-((y + x) ^ 2))) =
      ∫ t in Ioi x, exp (-(t ^ 2)) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self ((Ioi x).indicator (fun t ↦ exp (-(t ^ 2)))) x]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : 0 < y
    · rw [indicator_of_mem hy, indicator_of_mem (show y + x ∈ Ioi x by simp [hy])]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show y + x ∉ Ioi x by simp [hy])]
  unfold erfcx erfc
  simp_rw [kernel_shift]
  rw [integral_const_mul, hshift, mul_left_comm]

@[simp] theorem erfc_zero : erfc 0 = 1 := by
  have h : (∫ y in Ioi (0 : ℝ), exp (-(y ^ 2))) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [erfc, h]
  have hp : 0 < √π := by positivity
  field_simp

@[simp] theorem erfcx_zero : erfcx 0 = 1 := by
  simp [erfcx_eq_exp_mul_erfc]

private theorem integral_pos_halfline {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (h : ∀ y : ℝ, 0 < y → 0 < f y) : 0 < ∫ y in Ioi (0 : ℝ), f y := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (h y hy).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hi,
      Set.inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support f from
        fun y hy ↦ (h y hy).ne'), Real.volume_Ioi]
  exact ENNReal.zero_lt_top

private theorem integral_lt_halfline {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ y : ℝ, 0 < y → f y < g y) :
    (∫ y in Ioi (0 : ℝ), f y) < ∫ y in Ioi (0 : ℝ), g y := by
  rw [← sub_pos, ← integral_sub hg hf]
  exact integral_pos_halfline (hg.sub hf) fun y hy ↦ sub_pos.mpr (h y hy)

theorem erfcx_pos (x : ℝ) : 0 < erfcx x := by
  apply mul_pos (by positivity : 0 < 2 / √π)
  exact integral_pos_halfline (integrable_erfcx_kernel x).integrableOn fun _ _ ↦ exp_pos _

theorem erfcx_strictAnti : StrictAnti erfcx := by
  intro x z hxz
  unfold erfcx
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply integral_lt_halfline (integrable_erfcx_kernel z).integrableOn
    (integrable_erfcx_kernel x).integrableOn
  intro y hy
  exact Real.exp_lt_exp.mpr (sub_lt_sub_left
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hxz (by norm_num)) hy) _)

theorem erfcx_le_one {x : ℝ} (hx : 0 ≤ x) : erfcx x ≤ 1 :=
  (erfcx_strictAnti.antitone hx).trans_eq erfcx_zero

/-- Dropping the factor `exp (-y²)` gives a strict bound for a positive argument. -/
theorem erfcx_lt_inv {x : ℝ} (hx : 0 < x) : erfcx x < 1 / (√π * x) := by
  have hneg : -(2 * x) < 0 := by linarith
  have h := integral_lt_halfline (integrable_erfcx_kernel x).integrableOn
      (integrableOn_exp_mul_Ioi hneg 0) (by
        intro y hy
        apply Real.exp_lt_exp.mpr
        linarith [sq_pos_of_pos hy])
  unfold erfcx
  refine (mul_lt_mul_of_pos_left h (by positivity : 0 < 2 / √π)).trans_eq ?_
  rw [integral_exp_mul_Ioi hneg, mul_zero, exp_zero]
  have hp : 0 < √π := by positivity
  field_simp

@[simp] theorem F_zero (a : ℝ) : F a 0 = 0 := by simp [F]

@[simp] theorem F_zero_thickness (r : ℝ) : F 0 r = r := by simp [F]

theorem F_pos {a r : ℝ} (hr : 0 < r) : 0 < F a r :=
  mul_pos hr (erfcx_pos _)

theorem F_nonneg {a r : ℝ} (hr : 0 ≤ r) : 0 ≤ F a r :=
  mul_nonneg hr (erfcx_pos _).le

theorem F_le {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) : F a r ≤ r :=
  mul_le_of_le_one_right hr (erfcx_le_one (mul_nonneg ha hr))

theorem F_lt_inv {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    F a r < 1 / (√π * a) := by
  rcases hr.eq_or_lt with h | hr
  · rw [← h, F_zero]
    positivity
  refine (mul_lt_mul_of_pos_left (erfcx_lt_inv (mul_pos ha hr)) hr).trans_eq ?_
  have hp : 0 < √π := by positivity
  field_simp

theorem F_strictAnti_thickness {r : ℝ} (hr : 0 < r) : StrictAnti (fun a ↦ F a r) := by
  intro a b hab
  exact mul_lt_mul_of_pos_left (erfcx_strictAnti (mul_lt_mul_of_pos_right hab hr)) hr

/-- The complementary error function also has the finite-interval representation
`1 - erf x`. -/
theorem erfc_eq_one_sub (x : ℝ) :
    erfc x = 1 - 2 / √π * ∫ t in (0 : ℝ)..x, exp (-(t ^ 2)) := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := x)
    integrable_gaussian.integrableOn integrable_gaussian.integrableOn
  rw [← h, mul_sub, ← erfc, ← erfc, erfc_zero]
  ring

theorem hasDerivAt_erfc (x : ℝ) :
    HasDerivAt erfc (-(2 / √π * exp (-(x ^ 2)))) x := by
  have hg : Continuous (fun t : ℝ ↦ exp (-(t ^ 2))) := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter volume _) hg.continuousAt
  rw [funext erfc_eq_one_sub]
  exact (h.const_mul (2 / √π)).const_sub 1

theorem hasDerivAt_erfcx (x : ℝ) :
    HasDerivAt erfcx (2 * x * erfcx x - 2 / √π) x := by
  rw [funext erfcx_eq_exp_mul_erfc]
  convert (((hasDerivAt_id' x).pow 2).exp.mul (hasDerivAt_erfc x)) using 1
  have h : exp (x ^ 2) * exp (-(x ^ 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination (2 / √π) * h

theorem continuous_erfcx : Continuous erfcx :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_erfcx x).continuousAt

theorem hasDerivAt_F (a r : ℝ) :
    HasDerivAt (F a) ((1 + 2 * (a * r) ^ 2) * erfcx (a * r) - 2 * a * r / √π) r := by
  convert (hasDerivAt_id' r).mul
    ((hasDerivAt_erfcx (a * r)).comp r ((hasDerivAt_id' r).const_mul a)) using 1
  · rfl
  simp only [Function.comp_apply]
  ring

theorem continuous_F (a : ℝ) : Continuous (F a) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_F a r).continuousAt

private theorem rescaled_kernel (a : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun y : ℝ ↦ exp (-((r * y / r) ^ 2) - 2 * a * (r * y))) =
      fun y ↦ exp (-(y ^ 2) - 2 * (a * r) * y) := by
  funext y
  rw [mul_div_cancel_left₀ _ hr.ne']
  congr 1
  ring

private theorem integrableOn_rescaled (a : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ exp (-((y / r) ^ 2) - 2 * a * y)) (Ioi 0) := by
  have h := integrableOn_Ioi_comp_mul_left_iff
    (fun y : ℝ ↦ exp (-((y / r) ^ 2) - 2 * a * y)) 0 hr
  rw [mul_zero, rescaled_kernel a hr] at h
  exact h.mp (integrable_erfcx_kernel _).integrableOn

theorem F_eq_rescaled_integral (a : ℝ) {r : ℝ} (hr : 0 < r) :
    F a r = 2 / √π * ∫ y in Ioi (0 : ℝ), exp (-((y / r) ^ 2) - 2 * a * y) := by
  have h := integral_comp_mul_left_Ioi'
    (fun y : ℝ ↦ exp (-((y / r) ^ 2) - 2 * a * y)) 0 hr
  rw [mul_zero, smul_eq_mul, rescaled_kernel a hr] at h
  rw [← h, F, erfcx, mul_left_comm]

theorem F_strictMonoOn (a : ℝ) : StrictMonoOn (F a) (Ici 0) := by
  intro r hr s _ hrs
  have hs : 0 < s := lt_of_le_of_lt hr hrs
  rcases (mem_Ici.mp hr).eq_or_lt with h | hr
  · rw [← h, F_zero]
    exact F_pos hs
  rw [F_eq_rescaled_integral a hr, F_eq_rescaled_integral a hs]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply integral_lt_halfline (integrableOn_rescaled a hr) (integrableOn_rescaled a hs)
  intro y hy
  apply Real.exp_lt_exp.mpr
  exact sub_lt_sub_right (neg_lt_neg
    (sq_lt_sq₀ (by positivity) (by positivity) |>.mpr
      (div_lt_div_of_pos_left hy hr hrs))) _

/-! ## Rational mixture formula

Integrate a nonnegative two-variable kernel in the two orders. In the first
order the result is a Gaussian tail, in the second a rational multiplier.
-/

private theorem integral_shift_sq {a : ℝ} (ha : 0 ≤ a) (g : ℝ → ℝ) :
    (∫ u in Ioi (0 : ℝ), g u) = ∫ t in Ioi a, 2 * t * g (t ^ 2 - a ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 - a ^ 2
  have himage : f '' Ioi a = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact sub_pos.mpr ((sq_lt_sq₀ ha (ha.trans (mem_Ioi.mp ht).le)).mpr ht)
    · intro hu
      have hu' : a ^ 2 < u + a ^ 2 := lt_add_of_pos_left _ hu
      refine ⟨√(u + a ^ 2), (Real.lt_sqrt ha).mpr hu', ?_⟩
      simp [f, Real.sq_sqrt ((sq_nonneg a).trans hu'.le)]
  have hmono : MonotoneOn f (Ioi a) := by
    intro x hx y _ hxy
    exact sub_le_sub (pow_le_pow_left₀ (ha.trans (mem_Ioi.mp hx).le) hxy 2) le_rfl
  have hderiv : ∀ t ∈ Ioi a, HasDerivWithinAt f (2 * t) (Ioi a) t := by
    intro t _
    have hd : HasDerivAt f (2 * t) t := by
      simpa [f] using ((hasDerivAt_id' t).pow 2).sub_const (a ^ 2)
    exact hd.hasDerivWithinAt
  rw [← himage, integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi hderiv hmono]
  rfl

private def laplaceKernel (a r u t : ℝ) : ℝ :=
  exp (-(r ^ 2) * u) * exp (-(a ^ 2 + u) * t ^ 2)

private theorem integral_laplaceKernel_t (a r u : ℝ) :
    (∫ t in Ioi (0 : ℝ), laplaceKernel a r u t) =
      exp (-(r ^ 2) * u) * (√(π / (a ^ 2 + u)) / 2) := by
  unfold laplaceKernel
  rw [integral_const_mul, integral_gaussian_Ioi]

private theorem F_eq_integral_laplaceKernel {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    F a r = 2 * r ^ 2 / π *
      ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), laplaceKernel a r u t := by
  have hscale := integral_comp_mul_left_Ioi' (fun s : ℝ ↦ exp (-(s ^ 2))) a hr
  rw [smul_eq_mul, mul_comm r a] at hscale
  simp_rw [integral_laplaceKernel_t]
  rw [integral_shift_sq ha]
  have h : (∫ t in Ioi a, 2 * t * (exp (-(r ^ 2) * (t ^ 2 - a ^ 2)) *
      (√(π / (a ^ 2 + (t ^ 2 - a ^ 2))) / 2))) =
      √π * exp ((a * r) ^ 2) * ∫ t in Ioi a, exp (-((r * t) ^ 2)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ha.trans_lt ht
    dsimp only
    rw [add_sub_cancel, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq ht'.le]
    rw [show -(r ^ 2) * (t ^ 2 - a ^ 2) = (a * r) ^ 2 + -((r * t) ^ 2) by ring, exp_add]
    field_simp
  rw [h, F, erfcx_eq_exp_mul_erfc, erfc, ← hscale]
  have hp : 0 < √π := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt Real.pi_pos.le]

private theorem integral_laplaceKernel_u (a : ℝ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ u in Ioi (0 : ℝ), laplaceKernel a r u t) =
      exp (-(a ^ 2) * t ^ 2) / (r ^ 2 + t ^ 2) := by
  have hneg : -(r ^ 2 + t ^ 2) < 0 := by exact neg_neg_of_pos (by positivity)
  have h : (fun u ↦ laplaceKernel a r u t) =
      fun u ↦ exp (-(a ^ 2) * t ^ 2) * exp (-(r ^ 2 + t ^ 2) * u) := by
    funext u
    rw [laplaceKernel, ← exp_add, ← exp_add]
    congr 1
    ring
  rw [h, integral_const_mul, integral_exp_mul_Ioi hneg, mul_zero, exp_zero, neg_div_neg_eq]
  ring

private theorem integrable_laplaceKernel {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    Integrable (Function.uncurry (laplaceKernel a r))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hcont : Continuous (Function.uncurry (laplaceKernel a r)) := by
    unfold Function.uncurry laplaceKernel
    fun_prop
  apply (integrable_prod_iff hcont.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hp : 0 < a ^ 2 + u := add_pos_of_nonneg_of_pos (sq_nonneg a) hu
    exact ((integrable_exp_neg_mul_sq hp).const_mul (exp (-(r ^ 2) * u))).integrableOn
  · change Integrable (fun u ↦ ∫ t in Ioi (0 : ℝ), ‖laplaceKernel a r u t‖)
      (volume.restrict (Ioi 0))
    have hpos (u t : ℝ) : 0 < laplaceKernel a r u t := by
      unfold laplaceKernel
      positivity
    simp_rw [Real.norm_of_nonneg (hpos _ _).le]
    by_contra h
    have hp : 0 < F a r := F_pos hr
    rw [F_eq_integral_laplaceKernel ha hr, integral_undef h, mul_zero] at hp
    exact (lt_irrefl _) hp

/-- Equivalent rational representation in the positive square-root variable. -/
theorem F_eq_integral_rational_sq {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    F a r = 2 * r ^ 2 / π *
      ∫ t in Ioi (0 : ℝ), exp (-(a ^ 2) * t ^ 2) / (r ^ 2 + t ^ 2) := by
  rcases hr.eq_or_lt with h | hr
  · simp [← h]
  rw [F_eq_integral_laplaceKernel ha hr,
    integral_integral_swap (integrable_laplaceKernel ha hr)]
  simp_rw [integral_laplaceKernel_u a hr]

/-- The rational mixture identity of the paper, valid also at zero thickness
and at the origin. -/
theorem F_eq_integral_rational {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    F a r = 1 / π * ∫ y in Ioi (0 : ℝ),
      r ^ 2 / (r ^ 2 + y) * (exp (-(a ^ 2) * y) / √y) := by
  rw [F_eq_integral_rational_sq ha hr]
  conv_rhs => rw [integral_shift_sq (le_refl (0 : ℝ))]
  rw [show 2 * r ^ 2 / π = 1 / π * (2 * r ^ 2) by ring, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' := mem_Ioi.mp ht
  dsimp only
  rw [zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_sq ht'.le]
  field_simp

theorem integrableOn_rational {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    IntegrableOn (fun y ↦ r ^ 2 / (r ^ 2 + y) * (exp (-(a ^ 2) * y) / √y)) (Ioi 0) := by
  rcases hr.eq_or_lt with h | hr
  · simp [← h]
  by_contra h
  have hp : 0 < F a r := F_pos hr
  rw [F_eq_integral_rational ha hr.le, integral_undef h, mul_zero] at hp
  exact (lt_irrefl _) hp

end Vortex

end

