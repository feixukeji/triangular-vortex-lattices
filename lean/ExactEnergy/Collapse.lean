import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar collapse integral

Section 4.2 of the paper writes the reciprocal threshold as an integral
against the positive Gaussian mixture. We evaluate the integral using
`u = x² - a²` and the fundamental theorem of calculus on a half-line.
-/

open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace TriangularVortexLattices.ExactEnergy

/-- The density of the Gaussian mixture `νₐ` in (diff), for positive `u`. -/
def nuDensity (a u : ℝ) : ℝ :=
  1 / (2 * √π * (√(a ^ 2 + u)) ^ 3)

/-- The integrand in (bci), including the mixture density. -/
def collapseKernel (a u : ℝ) : ℝ :=
  u / (2 * π + u) * nuDensity a u

/-- Reciprocal collapse threshold in (bci). -/
def collapseIntegral (a : ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), collapseKernel a u

/-- The scalar threshold computed from the Gaussian mixture. -/
def collapseThreshold (a : ℝ) : ℝ := (collapseIntegral a)⁻¹

theorem collapseKernel_pos (a : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < collapseKernel a u := by
  unfold collapseKernel nuDensity
  positivity

private def rationalKernel (a x : ℝ) : ℝ :=
  (x ^ 2 - a ^ 2) / ((x ^ 2 + 2 * π - a ^ 2) * x ^ 2 * √π)

private theorem rationalKernel_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : a < x) :
    0 ≤ rationalKernel a x := by
  have h₁ : 0 < x ^ 2 - a ^ 2 := by nlinarith
  have h₂ : 0 < x ^ 2 + 2 * π - a ^ 2 := by linarith [Real.pi_pos]
  unfold rationalKernel
  positivity

/-- The substitution remains valid at zero thickness, where the original
integrand has an integrable singularity at the lower endpoint. -/
theorem collapseIntegral_substitution {a : ℝ} (ha : 0 ≤ a) :
    collapseIntegral a = ∫ x in Ioi a,
      (x ^ 2 - a ^ 2) / ((x ^ 2 + 2 * π - a ^ 2) * x ^ 2 * √π) := by
  let f : ℝ → ℝ := fun x => x ^ 2 - a ^ 2
  have himage : f '' Ioi a = Ioi (0 : ℝ) := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      change a < x at hx
      change 0 < x ^ 2 - a ^ 2
      nlinarith
    · intro hu
      change 0 < u at hu
      have hsq := Real.sq_sqrt (show 0 ≤ a ^ 2 + u by positivity)
      refine ⟨√(a ^ 2 + u), ?_, by unfold f; linarith⟩
      change a < √(a ^ 2 + u)
      nlinarith [Real.sqrt_nonneg (a ^ 2 + u)]
  have hinj : InjOn f (Ioi a) := by
    intro x hx y hy hxy
    change a < x at hx
    change a < y at hy
    unfold f at hxy
    nlinarith
  have hder : ∀ x ∈ Ioi a, HasDerivWithinAt f (2 * x) (Ioi a) x := by
    intro x _
    simpa [f] using (((hasDerivAt_id' x).pow 2).sub_const (a ^ 2)).hasDerivWithinAt
      (s := Ioi a)
  unfold collapseIntegral
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hder hinj (collapseKernel a)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := lt_of_le_of_lt ha hx
  simp only [f, smul_eq_mul, abs_of_pos (show 0 < 2 * x by positivity),
    collapseKernel, nuDensity, add_sub_cancel, Real.sqrt_sq hx'.le]
  rw [show 2 * π + (x ^ 2 - a ^ 2) = x ^ 2 + 2 * π - a ^ 2 by ring]
  field_simp

/-- The auxiliary improper integral `Iₐ` in (elementary). -/
def auxiliaryIntegral (a : ℝ) : ℝ :=
  ∫ x in Ioi a, (x ^ 2 + 2 * π - a ^ 2)⁻¹

private theorem evaluate_auxiliary {a : ℝ} (ha : 0 ≤ a)
    {P : ℝ → ℝ} {L : ℝ}
    (hP : ∀ x ∈ Ici a, HasDerivAt P ((x ^ 2 + 2 * π - a ^ 2)⁻¹) x)
    (hL : Tendsto P atTop (𝓝 L)) :
    auxiliaryIntegral a = L - P a ∧
    IntegrableOn (fun x => (x ^ 2 + 2 * π - a ^ 2)⁻¹) (Ioi a) := by
  have hp : ∀ x ∈ Ioi a, 0 ≤ (x ^ 2 + 2 * π - a ^ 2)⁻¹ := by
    intro x hx
    change a < x at hx
    exact inv_nonneg.mpr (by nlinarith [Real.pi_pos])
  exact ⟨integral_Ioi_of_hasDerivAt_of_nonneg' hP hp hL,
    integrableOn_Ioi_deriv_of_nonneg' hP hp hL⟩

private theorem auxiliary_below {a : ℝ} (ha : 0 ≤ a) (hlt : a ^ 2 < 2 * π) :
    auxiliaryIntegral a = Real.arccos (a / √(2 * π)) / √(2 * π - a ^ 2) ∧
    IntegrableOn (fun x => (x ^ 2 + 2 * π - a ^ 2)⁻¹) (Ioi a) := by
  let s := √(2 * π - a ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hs2 : s ^ 2 = 2 * π - a ^ 2 := Real.sq_sqrt (by linarith)
  have hP : ∀ x ∈ Ici a, HasDerivAt (fun y => Real.arctan (y / s) / s)
      ((x ^ 2 + 2 * π - a ^ 2)⁻¹) x := by
    intro x _
    rw [show x ^ 2 + 2 * π - a ^ 2 = x ^ 2 + s ^ 2 by linarith]
    convert (((hasDerivAt_id' x).div_const s).arctan.div_const s) using 1
    have h : 0 < x ^ 2 + s ^ 2 := by positivity
    field_simp
    ring
  have hL : Tendsto (fun y => Real.arctan (y / s) / s) atTop (𝓝 ((π / 2) / s)) :=
    ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const hs)).div_const s
  obtain ⟨hI, hInt⟩ := evaluate_auxiliary ha hP hL
  refine ⟨?_, hInt⟩
  have he : √(1 + (a / s) ^ 2) = √(2 * π) / s := by
    rw [show 1 + (a / s) ^ 2 = 2 * π / s ^ 2 by field_simp; linarith,
      Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  rw [hI, Real.arccos_eq_pi_div_two_sub_arcsin, Real.arctan_eq_arcsin, he,
    div_div_div_cancel_right₀ hs.ne', sub_div]

private theorem auxiliary_above {a : ℝ} (ha : 0 ≤ a) (hgt : 2 * π < a ^ 2) :
    auxiliaryIntegral a =
      Real.log ((a + √(a ^ 2 - 2 * π)) / √(2 * π)) / √(a ^ 2 - 2 * π) ∧
    IntegrableOn (fun x => (x ^ 2 + 2 * π - a ^ 2)⁻¹) (Ioi a) := by
  let s := √(a ^ 2 - 2 * π)
  have hs : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hgt)
  have hs2 : s ^ 2 = a ^ 2 - 2 * π := Real.sq_sqrt (by linarith)
  have hsa : s < a := by nlinarith [Real.pi_pos]
  have hP : ∀ x ∈ Ici a, HasDerivAt
      (fun y => Real.log ((y - s) / (y + s)) / (2 * s))
      ((x ^ 2 + 2 * π - a ^ 2)⁻¹) x := by
    intro x hx
    have h₁ : 0 < x - s := sub_pos.mpr (hsa.trans_le hx)
    have h₂ : 0 < x + s := add_pos (hs.trans (hsa.trans_le hx)) hs
    have h₃ : 0 < (x - s) / (x + s) := div_pos h₁ h₂
    rw [show x ^ 2 + 2 * π - a ^ 2 = (x - s) * (x + s) by nlinarith]
    convert ((((hasDerivAt_id' x).sub_const s).div
      ((hasDerivAt_id' x).add_const s) h₂.ne').log h₃.ne').div_const (2 * s) using 1
    simp only [Pi.div_apply]
    field_simp
    ring
  have hratio : Tendsto (fun y => (y - s) / (y + s)) atTop (𝓝 1) := by
    have h : Tendsto (fun y : ℝ => 2 * s / (y + s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ s tendsto_id)
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h'
    apply h'.congr'
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
    have hy' : 0 < y + s := add_pos hy hs
    field_simp
    ring
  have hL : Tendsto (fun y => Real.log ((y - s) / (y + s)) / (2 * s))
      atTop (𝓝 0) := by
    simpa using (hratio.log one_ne_zero).div_const (2 * s)
  obtain ⟨hI, hInt⟩ := evaluate_auxiliary ha hP hL
  refine ⟨?_, hInt⟩
  have hp : 0 < a + s := by positivity
  have he : (a - s) / (a + s) = (((a + s) / √(2 * π)) ^ 2)⁻¹ := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith
  rw [hI, he, Real.log_inv, Real.log_pow]
  change _ = Real.log ((a + s) / √(2 * π)) / s
  push_cast
  ring

private theorem inverseSquareTerm {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in Ioi a, a ^ 2 / x ^ 2) = a ∧
      IntegrableOn (fun x => a ^ 2 / x ^ 2) (Ioi a) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp
  have hP : ∀ x ∈ Ici a, HasDerivAt (fun y => -(a ^ 2) / y) (a ^ 2 / x ^ 2) x := by
    intro x hx
    have hx' : 0 < x := h.trans_le hx
    convert (hasDerivAt_const x (-(a ^ 2))).div (hasDerivAt_id' x) hx'.ne' using 1
    ring
  have hL : Tendsto (fun y => -(a ^ 2) / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hp : ∀ x ∈ Ioi a, 0 ≤ a ^ 2 / x ^ 2 := fun _ _ => by positivity
  refine ⟨?_, integrableOn_Ioi_deriv_of_nonneg' hP hp hL⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hP hp hL]
  field_simp
  ring

/-- The partial fraction identity of (elementary), away from the double pole. -/
theorem collapseIntegral_eq_auxiliary {a : ℝ} (ha : 0 ≤ a) (hne : a ^ 2 ≠ 2 * π) :
    collapseIntegral a =
      (2 * π * auxiliaryIntegral a - a) / (√π * (2 * π - a ^ 2)) := by
  have hI : IntegrableOn (fun x => (x ^ 2 + 2 * π - a ^ 2)⁻¹) (Ioi a) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (auxiliary_below ha h).2
    · exact (auxiliary_above ha h).2
  obtain ⟨hA, hAint⟩ := inverseSquareTerm ha
  rw [collapseIntegral_substitution ha]
  calc
    _ = ∫ x in Ioi a, (2 * π * (x ^ 2 + 2 * π - a ^ 2)⁻¹ - a ^ 2 / x ^ 2) /
        (√π * (2 * π - a ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      change a < x at hx
      have hx' : 0 < x := ha.trans_lt hx
      have hd : 0 < x ^ 2 + 2 * π - a ^ 2 := by nlinarith [Real.pi_pos]
      have hd' : 2 * π - a ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp
      ring
    _ = _ := by
      rw [integral_div, integral_sub (hI.const_mul (2 * π)) hAint, integral_const_mul, hA]
      rfl

/-- The elementary formula at the exceptional thickness. -/
theorem collapseIntegral_eq_critical {a : ℝ} (ha : 0 ≤ a) (he : a ^ 2 = 2 * π) :
    collapseIntegral a = 2 / (3 * √π * a) := by
  have ha' : 0 < a := by nlinarith [Real.pi_pos]
  let P (x : ℝ) := ((a ^ 2 / 3) / x ^ 3 - 1 / x) / √π
  have hP : ∀ x ∈ Ici a, HasDerivAt P (rationalKernel a x) x := by
    intro x hx
    have hx' : 0 < x := ha'.trans_le hx
    have h₁ := (hasDerivAt_const x (a ^ 2 / 3)).div
      ((hasDerivAt_id' x).pow 3) (pow_ne_zero 3 hx'.ne')
    have h₂ := (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hx'.ne'
    convert (h₁.sub h₂).div_const √π using 1
    unfold rationalKernel
    simp only [Pi.pow_apply]
    rw [show x ^ 2 + 2 * π - a ^ 2 = x ^ 2 by linarith]
    field_simp
    ring
  have hL : Tendsto P atTop (𝓝 0) := by
    have h₁ : Tendsto (fun x : ℝ => (a ^ 2 / 3) / x ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0))
    have h₂ : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [P] using (h₁.sub h₂).div_const √π
  rw [collapseIntegral_substitution ha]
  change (∫ x in Ioi a, rationalKernel a x) = _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hP (fun _ hx =>
    rationalKernel_nonneg ha hx) hL]
  unfold P
  field_simp
  ring

/-- Trigonometric branch of (elementary). -/
theorem collapseIntegral_eq_arccos {a : ℝ} (ha : 0 ≤ a) (hlt : a ^ 2 < 2 * π) :
    collapseIntegral a =
      (2 * π * (Real.arccos (a / √(2 * π)) / √(2 * π - a ^ 2)) - a) /
        (√π * (2 * π - a ^ 2)) := by
  rw [collapseIntegral_eq_auxiliary ha hlt.ne, (auxiliary_below ha hlt).1]

/-- Logarithmic branch of (elementary). -/
theorem collapseIntegral_eq_log {a : ℝ} (ha : 0 ≤ a) (hgt : 2 * π < a ^ 2) :
    collapseIntegral a =
      (2 * π * (Real.log ((a + √(a ^ 2 - 2 * π)) / √(2 * π)) / √(a ^ 2 - 2 * π)) - a) /
        (√π * (2 * π - a ^ 2)) := by
  rw [collapseIntegral_eq_auxiliary ha hgt.ne', (auxiliary_above ha hgt).1]

@[simp] theorem collapseIntegral_zero : collapseIntegral 0 = 1 / (2 * √2) := by
  rw [collapseIntegral_eq_arccos le_rfl (by simpa using Real.pi_pos), zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_div, Real.arccos_zero, sub_zero, sub_zero, Real.sqrt_mul (by norm_num)]
  field_simp
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

/-- The zero-thickness value from Theorem 1(iii). -/
@[simp] theorem collapseThreshold_zero : collapseThreshold 0 = 2 * √2 := by
  simp [collapseThreshold]

theorem collapseKernel_le {a b u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu : 0 < u) :
    collapseKernel b u ≤ collapseKernel a u := by
  unfold collapseKernel nuDensity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by nlinarith)) _

/-- The singularity at zero thickness is integrable. The same majorant
works for every positive thickness. -/
theorem collapseKernel_integrable (a : ℝ) :
    IntegrableOn (collapseKernel a) (Ioi (0 : ℝ)) := by
  have h₀ : IntegrableOn (collapseKernel 0) (Ioi (0 : ℝ)) := by
    by_contra hn
    have h : collapseIntegral 0 = 0 := integral_undef hn
    rw [collapseIntegral_zero] at h
    exact (show 0 < 1 / (2 * √2) by positivity).ne' h
  refine h₀.mono' ?_ ?_
  · unfold collapseKernel nuDensity
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (collapseKernel_pos a hu)]
    have h := collapseKernel_le le_rfl (abs_nonneg a) hu
    simpa [collapseKernel, nuDensity] using h

theorem collapseIntegral_pos (a : ℝ) : 0 < collapseIntegral a := by
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] collapseKernel a := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    exact (collapseKernel_pos a hu).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hpos (collapseKernel_integrable a)).2
  rw [inter_eq_self_of_subset_right
    (show Ioi (0 : ℝ) ⊆ Function.support (collapseKernel a) from
      fun u hu => (collapseKernel_pos a hu).ne')]
  simp

theorem collapseThreshold_pos (a : ℝ) : 0 < collapseThreshold a :=
  inv_pos.mpr (collapseIntegral_pos a)

theorem collapseThreshold_monotone : MonotoneOn collapseThreshold (Ici (0 : ℝ)) := by
  intro a ha b _ hab
  apply (inv_le_inv₀ (collapseIntegral_pos a) (collapseIntegral_pos b)).2
  apply setIntegral_mono_on (collapseKernel_integrable b) (collapseKernel_integrable a)
    measurableSet_Ioi
  exact fun _ hu => collapseKernel_le ha hab hu

end TriangularVortexLattices.ExactEnergy
