import ExactCertificates.PeriodicIdentity

/-!
# The Gaussian spectra of the core columns

The entire finite expansion is used on both sides of the Fourier
identity. Its angular frequencies lie in [0,15/18]. The wider Gaussian
on the direct side gives uniform decay for the direct and dual columns.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open MeasureTheory Spectrum
open scoped Real
namespace Pole

def H : ℝ := 27/50
def coreWidth (y : ℝ) := (beta:ℂ) * (H - (y:ℂ) * Complex.I)

theorem coreWidth_re (y : ℝ) : (coreWidth y).re = beta*H := by
  simp [coreWidth, Complex.mul_re]

theorem coreWidth_normSq (y : ℝ) : Complex.normSq (coreWidth y) = 3/4 * (H^2+y^2) := by
  rw [← beta_sq, Complex.normSq_apply]
  simp [coreWidth, Complex.mul_re, Complex.mul_im]
  ring

theorem coreWidth_bound {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 15/18) : ‖coreWidth y‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← Complex.normSq_eq_norm_sq, coreWidth_normSq, H]
  linarith only [pow_le_pow_left₀ hy hy' 2]

theorem coreAmplitude : (beta*H)⁻¹ ≤ 22/10 := by
  have hb := beta_pos
  rw [H, ← one_div, div_le_iff₀ (by positivity)]
  linarith [beta_bounds.1]

theorem coreRate (y : ℝ) :
    rate (coreWidth y) = ((-π*(H-h):ℝ):ℂ) + (π:ℂ)*Complex.I*y := by
  have hb : (beta:ℂ) ≠ 0 := by exact_mod_cast beta_pos.ne'
  rw [rate, coreWidth]
  push_cast
  field_simp
  ring

theorem coreRate_bound {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 15/18) :
    ‖rate (coreWidth y)‖ ≤ 4 := by
  rw [coreRate]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
    abs_of_nonneg (by norm_num [H,h] : 0 ≤ H-h), norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hy, abs_of_pos Real.pi_pos, H, h]
  linarith only [Real.pi_lt_d4, mul_le_mul_of_nonneg_left hy' Real.pi_pos.le]

theorem coreRate_decay (y : ℝ) : (rate (coreWidth y)).re ≤ -(31/50) := by
  rw [coreRate]
  simp [Complex.mul_re, Complex.mul_im, H, h]
  linarith only [Real.pi_gt_d4]

theorem coreDual_decay {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 15/18) :
    (rate (coreWidth y)⁻¹).re ≤ -(31/50) := by
  have he : (coreWidth y)⁻¹.re / beta = H / (3/4 * (H^2+y^2)) := by
    rw [Complex.inv_re, coreWidth_re, coreWidth_normSq]
    have hb := beta_pos
    field_simp
  have hH : 0 < H := by norm_num [H]
  have hl : H / (3/4 * (H^2 + (15/18)^2)) ≤ H / (3/4 * (H^2 + y^2)) :=
    div_le_div_of_nonneg_left hH.le (by positivity)
      (by linarith only [pow_le_pow_left₀ hy hy' 2])
  rw [rate_re, he]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hl h) Real.pi_pos.le).trans ?_
  unfold H h
  linarith only [Real.pi_gt_d6]

theorem coreDual_rate : π * (h + (beta*H)⁻¹ / beta) ≤ 10 := by
  have hd := div_le_div₀ (by norm_num : (0:ℝ) ≤ 22/10) coreAmplitude
    (by norm_num : (0:ℝ) < 433/500) beta_bounds.1
  have hb := beta_pos
  exact (mul_le_mul Real.pi_lt_d4.le (add_le_add le_rfl hd)
    (by unfold h H; positivity) (by norm_num)).trans (by norm_num [h])

namespace Expansion

local instance finiteMeasure (α : Type*) [Fintype α] : MeasurableSpace α := ⊤
local instance finiteSingleton (α : Type*) [Fintype α] : MeasurableSingletonClass α :=
  ⟨fun _ => trivial⟩

variable {ι : Type*} [Fintype ι]
variable (E : Expansion ι)

def coreSpectrum : Spectrum (Measure.count : Measure ι) :=
  Spectrum.sequence E.a (fun i => coreWidth (E.u i)) (hasSum_fintype _).summable
    (mul_pos beta_pos (by norm_num [H] : 0 < H)) one_pos
    (fun i => (coreWidth_re _).ge) (fun i => coreWidth_bound (E.nonneg i) (E.upper i))

def coreDirect := E.coreSpectrum.normalized.profile
def coreDual := E.coreSpectrum.dual.normalized.profile

theorem coreSpectrum_mass : E.coreSpectrum.mass = E.mass := by
  rw [Spectrum.mass, integral_count]
  rfl

theorem direct_eq (t : ℝ) : E.coreDirect t = Real.exp (-π*(H-h)*t) * E.value t := by
  rw [coreDirect, Waves.profile, Waves.moment, integral_count, value_eq, ← Complex.re_ofReal_mul]
  congr 1
  rw [cvalue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Waves.term, Waves.coeff, pow_zero, one_mul]
  change E.a i * Complex.exp (rate (coreWidth (E.u i)) * t) = _
  rw [coreRate, add_mul, Complex.exp_add, Complex.ofReal_exp]
  unfold phase
  push_cast
  ring

theorem core_direct_bound (hm : E.mass ≤ 120) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv k E.coreDirect t| ≤ 4^k * 120 * Real.exp (-(31/50)*t) := by
  apply (E.coreSpectrum.normalized.derivative_bound k (fun _ => coreRate_decay _) ht).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Waves.absMoment, integral_count]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [mass, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Waves.coeff, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (coreRate_bound (E.nonneg i) (E.upper i)) k) (norm_nonneg _)

theorem core_dual_bound (hm : E.mass ≤ 120) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv k E.coreDual t| ≤ 10^k * 264 * Real.exp (-(31/50)*t) := by
  apply (E.coreSpectrum.dual.normalized.derivative_bound k
    (fun i => coreDual_decay (E.nonneg i) (E.upper i)) ht).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply (E.coreSpectrum.dual.normalized.absMoment_bound k).trans
  rw [normalized_mass]
  have hd := E.coreSpectrum.dual_mass
  rw [E.coreSpectrum_mass] at hd
  have hm' : E.coreSpectrum.dual.mass ≤ 264 :=
    hd.trans ((mul_le_mul coreAmplitude hm
      (E.coreSpectrum_mass ▸ E.coreSpectrum.mass_nonneg) (by norm_num)).trans (by norm_num))
  exact mul_le_mul (pow_le_pow_left₀ E.coreSpectrum.dual.normalized.nonneg coreDual_rate k)
    hm' E.coreSpectrum.dual.mass_nonneg (by positivity)

theorem core_curvature (hm : E.mass ≤ 120) {t : ℝ} (ht : 0 ≤ t) :
    (|iteratedDeriv 2 E.coreDirect t| + |iteratedDeriv 2 E.coreDual t|) / 2 ≤ 14160 := by
  linarith only [E.core_direct_bound hm 2 ht, E.core_dual_bound hm 2 ht,
    Real.exp_le_one_iff.mpr (show -(31/50)*t ≤ 0 by linarith)]

end Expansion

def periodicDirect : Order → ℤ → ℝ → ℝ
  | .simple, n => (simpleExpansion n).coreDirect
  | .double, n => (doubleExpansion n).coreDirect

def periodicDual : Order → ℤ → ℝ → ℝ
  | .simple, n => (simpleExpansion n).coreDual
  | .double, n => (doubleExpansion n).coreDual

theorem simple_mass_le (n : ℤ) : (simpleExpansion n).mass ≤ 120 := by
  rw [simple_mass]
  exact weighted_bounds.1.le

theorem double_mass_le (n : ℤ) : (doubleExpansion n).mass ≤ 120 := by
  rw [double_mass]
  linarith only [weighted_bounds.2.1]

set_option maxHeartbeats 1000000 in
theorem periodic_curvature (j : Order) (n : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    (|iteratedDeriv 2 (periodicDirect j n) t| + |iteratedDeriv 2 (periodicDual j n) t|)/2 ≤ 14160 := by
  cases j
  · exact (simpleExpansion n).core_curvature (simple_mass_le n) ht
  · exact (doubleExpansion n).core_curvature (double_mass_le n) ht

end Pole
end
end TriangularVortexLattices.ExactCertificates
