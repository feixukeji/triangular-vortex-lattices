module

public import ExactIntegration.Units
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# From a three-dimensional interaction to the normalized physical multiplier

The Fourier variable in the axial direction is k/(2π), since k is an
angular wave number. The squared transform supplies the averaging weight
and the physical scale is the two-dimensional multiplier at zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter
open scoped FourierTransform
namespace Vortex
set_option maxHeartbeats 650000

/-- Squared modulus of the axial ground state. -/
def axialDensity (ℓ z : ℝ) := (√π * ℓ)⁻¹ * exp (-((z/ℓ)^2))

theorem axialDensity_integral {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ z : ℝ, axialDensity ℓ z) = 1 := by
  have he := Measure.integral_comp_div (fun y : ℝ => exp (-(y^2))) ℓ
  have hg : (∫ y : ℝ, exp (-(y^2))) = √π := by simpa using integral_gaussian 1
  rw [hg,abs_of_pos hℓ,smul_eq_mul] at he
  unfold axialDensity
  rw [integral_const_mul,he]
  field_simp

theorem axialDensity_fourier {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℝ) :
    𝓕 (fun z : ℝ => (axialDensity ℓ z : ℂ)) (k/(2*π)) =
      ((exp (-(k^2*ℓ^2)/4) : ℝ) : ℂ) := by
  let t := ((-(k*ℓ) : ℝ) : ℂ)
  let φ (x : ℝ) := Complex.exp (Complex.I*t*x) * Complex.exp (-(1:ℂ)*x^2)
  have hφ : (∫ x, φ x) = (√π : ℂ) * (exp (-(k^2*ℓ^2)/4) : ℂ) := by
    have e : ((√π : ℝ) : ℂ) = (π : ℂ)^(1/2:ℂ) := by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow pi_pos.le]
      push_cast
      rfl
    unfold φ
    rw [fourierIntegral_gaussian (b := 1) (by simp), div_one, e]
    congr 1
    rw [Complex.ofReal_exp]
    congr 1
    unfold t
    push_cast
    ring
  have he := Measure.integral_comp_div φ ℓ
  rw [abs_of_pos hℓ, hφ, Complex.real_smul] at he
  calc
    _ = (((√π * ℓ)⁻¹ : ℝ) : ℂ) * ∫ x : ℝ, φ (x/ℓ) := by
      rw [fourier_real_eq_integral_exp_smul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have h : (((-2*π*x*(k/(2*π)):ℝ):ℂ) * Complex.I) = Complex.I*t*((x/ℓ:ℝ):ℂ) := by
        unfold t
        push_cast
        have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
        have hz : (ℓ:ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
        field_simp
      dsimp only
      rw [h]
      simp only [axialDensity,smul_eq_mul,φ,Complex.ofReal_mul,Complex.ofReal_exp,
        Complex.ofReal_neg,Complex.ofReal_pow,neg_one_mul]
      ring
    _ = _ := by
      rw [he, Complex.ofReal_inv, Complex.ofReal_mul]
      have hs : (√π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : √π ≠ 0)
      have hz : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
      field_simp

theorem axialDensity_fourier_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℝ) :
    ‖𝓕 (fun z : ℝ => (axialDensity ℓ z : ℂ)) (k/(2*π))‖^2 = exp (-(k^2 * ℓ^2)/2) := by
  rw [axialDensity_fourier hℓ, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
      sq, ← Real.exp_add]
  congr 1
  ring

/-- Perpendicular dipoles in three dimensions. -/
def multiplier3D (hbar mass aS d k kz : ℝ) :=
  4*π*hbar^2/mass * (aS + d * (3*kz^2/(k^2+kz^2) - 1))

/-- Axially averaged interaction with measure dk_z/(2π). -/
def projectedMultiplier (hbar mass ℓ aS d k : ℝ) :=
  ∫ kz : ℝ, multiplier3D hbar mass aS d k kz *
    ‖𝓕 (fun z : ℝ => (axialDensity ℓ z : ℂ)) (kz/(2*π))‖^2 / (2*π)

def physicalScale (hbar mass ℓ aS d : ℝ) :=
  4*π*hbar^2*(aS+2*d)/(mass*√(2*π)*ℓ)

theorem physicalScale_pos {hbar mass ℓ aS d : ℝ} (hh : 0 < hbar) (hm : 0 < mass)
    (hℓ : 0 < ℓ) (hp : 0 < aS+2*d) : 0 < physicalScale hbar mass ℓ aS d := by
  unfold physicalScale
  positivity

theorem projectedMultiplier_eq_axial (hbar mass aS d k : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    projectedMultiplier hbar mass ℓ aS d k =
      (4*π*hbar^2/mass/(2*π)) * ((ℓ/√2)⁻¹ * axialAverage (ℓ*k/√2) aS d) := by
  let c := ℓ/√2
  have hc : 0 < c := by unfold c; positivity
  let f (y : ℝ) := exp (-(y^2)) * (aS + d * (3*y^2/((ℓ*k/√2)^2+y^2) - 1))
  have h := Measure.integral_comp_mul_left f c
  rw [abs_of_pos (inv_pos.mpr hc),smul_eq_mul] at h
  change _ = (4*π*hbar^2/mass/(2*π)) * (c⁻¹ * ∫ y, f y)
  rw [← h, ← integral_const_mul, projectedMultiplier]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hk : ℓ*k/√2 = c*k := by unfold c; ring
  have hz : -((c*z)^2) = -(z^2*ℓ^2)/2 := by
    unfold c
    rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
    ring
  have he : 3*(c*z)^2/((c*k)^2+(c*z)^2) = 3*z^2/(k^2+z^2) := by
    rw [mul_pow,mul_pow,← mul_add,mul_left_comm, mul_div_mul_left _ _ (by positivity)]
  simp only [f, hk, hz, he, axialDensity_fourier_sq hℓ, multiplier3D]
  ring

/-- Exact three-dimensional to two-dimensional conversion in flux-area units. -/
theorem projectedMultiplier_scaled {hbar mass ℓz ℓB aS d r : ℝ}
    (hh : 0 < hbar) (hm : 0 < mass) (hz : 0 < ℓz) (hB : 0 < ℓB)
    (hp : 0 < aS+2*d) (hr : 0 ≤ r) :
    projectedMultiplier hbar mass ℓz aS d (2*π*r/(√(2*π)*ℓB)) /
        physicalScale hbar mass ℓz aS d =
      1 - physicalB (physicalA ℓz ℓB) aS d * F (physicalA ℓz ℓB) r := by
  rw [projectedMultiplier_eq_axial _ _ _ _ _ hz, ← physical_multiplier hz.le hB hr hp,
    physicalScale, Real.sqrt_mul (by norm_num)]
  field_simp
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt pi_pos.le]
  ring

theorem projectedMultiplier_zero {hbar mass ℓ aS d : ℝ} (hh : 0 < hbar) (hm : 0 < mass)
    (hℓ : 0 < ℓ) (hp : 0 < aS+2*d) :
    projectedMultiplier hbar mass ℓ aS d 0 = physicalScale hbar mass ℓ aS d := by
  have h := projectedMultiplier_scaled hh hm hℓ (by norm_num : (0:ℝ) < 1) hp
    (le_refl (0:ℝ))
  simp only [mul_zero, zero_div, F, zero_mul, sub_zero] at h
  exact (div_eq_one_iff_eq (physicalScale_pos hh hm hℓ hp).ne').mp h

private theorem multiplier3D_bound (hbar mass aS d k z : ℝ) :
    |multiplier3D hbar mass aS d k z| ≤ |4*π*hbar^2/mass| * (|aS| + |d| * 2) := by
  have he : 3*z^2/(k^2+z^2) ≤ 3 := by
    rcases (show 0 ≤ k^2+z^2 by positivity).eq_or_lt with he|he
    · rw [← he,div_zero]; norm_num
    rw [div_le_iff₀ he]
    nlinarith [sq_nonneg k]
  have hq : 0 ≤ 3*z^2/(k^2+z^2) := by positivity
  have h : |3*z^2/(k^2+z^2)-1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  rw [multiplier3D,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (abs_nonneg _)) _

theorem projectedMultiplier_integrable (hbar mass aS d k : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Integrable (fun kz : ℝ => multiplier3D hbar mass aS d k kz *
      ‖𝓕 (fun z : ℝ => (axialDensity ℓ z : ℂ)) (kz/(2*π))‖^2 / (2*π)) := by
  simp_rw [axialDensity_fourier_sq hℓ]
  have h := integrable_exp_neg_mul_sq (show 0 < ℓ^2/2 by positivity)
  apply Integrable.mono' ((h.const_mul (|4*π*hbar^2/mass| * (|aS| + |d| * 2))).div_const (2*π))
  · unfold multiplier3D
    exact Measurable.aestronglyMeasurable (by fun_prop)
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (exp_pos _),abs_of_pos two_pi_pos,
      show -(z^2 * ℓ^2)/2 = -(ℓ^2/2)*z^2 by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (multiplier3D_bound _ _ _ _ _ _) (exp_pos _).le) two_pi_pos.le

def magneticLength (hbar mass Ω : ℝ) := √(hbar/(2*mass*Ω))

def axialLength (hbar mass ωz : ℝ) := √(hbar/(mass*ωz))

/-- The two oscillator lengths determine thickness by the frequency ratio. -/
theorem physicalA_eq_frequencies {hbar mass Ω ωz : ℝ}
    (hh : 0 < hbar) (hm : 0 < mass) (hΩ : 0 < Ω) (hz : 0 < ωz) :
    physicalA (axialLength hbar mass ωz) (magneticLength hbar mass Ω) =
      √(2*π*Ω/ωz) := by
  rw [physicalA, axialLength, magneticLength, ← Real.sqrt_mul pi_pos.le,
      ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

end Vortex
end
