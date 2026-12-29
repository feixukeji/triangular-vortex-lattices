import ExactCertificates.Spectrum
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spectral derivatives with uniform bounds

Bounded complex exponents permit differentiation of every order under the
integral, including after removing a common Gaussian factor. We keep the
absolute moments in the estimate so that the sharper direct second-moment
bound from §8 can be used without replacing it by a supremum.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open SQ MeasureTheory Set Filter Topology
open scoped Real FourierTransform ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

structure Waves (μ : Measure α) where
  weight : α → ℂ
  exponent : α → ℂ
  integrable : Integrable weight μ
  measurable : Measurable exponent
  bound : ℝ
  nonneg : 0 ≤ bound
  bounded : ∀ y, ‖exponent y‖ ≤ bound

namespace Waves

variable (W : Waves μ)

def coeff (n : ℕ) (y : α) := W.exponent y ^ n * W.weight y

def term (n : ℕ) (t : ℝ) (y : α) := W.coeff n y * Complex.exp (W.exponent y * t)

def moment (n : ℕ) (t : ℝ) := ∫ y, W.term n t y ∂μ

def profile (t : ℝ) := (W.moment 0 t).re

def absMoment (n : ℕ) := ∫ y, ‖W.coeff n y‖ ∂μ

theorem coeff_int (n : ℕ) : Integrable (W.coeff n) μ := by
  refine W.integrable.bdd_mul (W.measurable.pow_const n).aestronglyMeasurable
    (c := W.bound^n) (Eventually.of_forall fun y => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (W.bounded y) n

theorem term_norm (n : ℕ) (t : ℝ) (y : α) :
    ‖W.term n t y‖ = ‖W.coeff n y‖ * Real.exp ((W.exponent y).re * t) := by
  simp [term, Complex.norm_exp, Complex.mul_re]

theorem term_local (n : ℕ) (y : α) {t R : ℝ} (ht : |t| ≤ R) :
    ‖W.term n t y‖ ≤ ‖W.coeff n y‖ * Real.exp (W.bound * R) := by
  rw [term_norm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul ((Complex.abs_re_le_norm _).trans (W.bounded y)) ht
    (abs_nonneg _) W.nonneg

theorem term_int (n : ℕ) (t : ℝ) : Integrable (W.term n t) μ := by
  refine ((W.coeff_int n).norm.mul_const (Real.exp (W.bound*|t|))).mono' ?_
    (Eventually.of_forall fun y => W.term_local n y le_rfl)
  exact (W.coeff_int n).aestronglyMeasurable.mul
    ((W.measurable.mul measurable_const).cexp.aestronglyMeasurable)

theorem term_deriv (n : ℕ) (t : ℝ) (y : α) :
    HasDerivAt (fun x => W.term n x y) (W.term (n+1) t y) t := by
  have h := (((hasDerivAt_id' t).ofReal_comp.const_mul
    (W.exponent y)).cexp.const_mul (W.coeff n y))
  apply h.congr_deriv
  simp only [term, coeff, pow_succ, Complex.ofReal_one]
  ring

theorem moment_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (W.moment n) (W.moment (n+1) t) t := by
  have hs : {u : ℝ | |u| < |t|+1} ∈ 𝓝 t :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by linarith))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := W.term n) (F' := W.term (n+1)) hs
    (Eventually.of_forall fun x => (W.term_int n x).aestronglyMeasurable)
    (W.term_int n t) (W.term_int (n+1) t).aestronglyMeasurable
    (Eventually.of_forall fun y u hu => W.term_local (n+1) y (le_of_lt hu))
    ((W.coeff_int (n+1)).norm.mul_const (Real.exp (W.bound*(|t|+1))))
    (Eventually.of_forall fun y u _ => W.term_deriv n u y)).2

theorem re_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => (W.moment n x).re) (W.moment (n+1) t).re t := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (W.moment_deriv n t)

theorem iterated (n : ℕ) :
    iteratedDeriv n W.profile = fun t => (W.moment n t).re := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (W.re_deriv n t).deriv

theorem smooth (n : ℕ) : ContDiff ℝ n W.profile := by
  have h (k : ℕ) : Differentiable ℝ (iteratedDeriv k W.profile) := by
    rw [iterated]
    exact fun t => (W.re_deriv k t).differentiableAt
  exact contDiff_nat_iff_iteratedDeriv.mpr
    ⟨fun k _ => (h k).continuous, fun k _ => h k⟩

theorem absMoment_bound (n : ℕ) : W.absMoment n ≤ W.bound^n * W.absMoment 0 := by
  unfold absMoment
  rw [← integral_const_mul]
  refine integral_mono (W.coeff_int n).norm ((W.coeff_int 0).norm.const_mul _) ?_
  intro y
  simp only [coeff, pow_zero, one_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (W.bounded y) n) (norm_nonneg _)

theorem derivative_bound (n : ℕ) {c t : ℝ} (hc : ∀ y, (W.exponent y).re ≤ -c)
    (ht : 0 ≤ t) :
    |iteratedDeriv n W.profile t| ≤ W.absMoment n * Real.exp (-c*t) := by
  rw [iterated]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold moment absMoment
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((W.coeff_int n).norm.mul_const _)
    (Eventually.of_forall fun y => ?_)
  rw [term_norm]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hc y) ht)) (norm_nonneg _)

end Waves

namespace Spectrum

def beta : ℝ := Real.sqrt 3 / 2
def h : ℝ := 17 / 50

theorem beta_pos : 0 < beta := by unfold beta; positivity

theorem beta_sq : beta^2 = (3 : ℝ)/4 := by
  unfold beta
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem beta_bounds : 433/500 ≤ beta ∧ beta ≤ 1 := by
  constructor <;> nlinarith [beta_sq, beta_pos]

/-- Exponential rate in the t coordinate after normalization by exp(πht). -/
def rate (z : ℂ) := (π:ℂ) * (h - z / beta)

theorem rate_norm (z : ℂ) : ‖rate z‖ ≤ π * (h + ‖z‖/beta) := by
  have hh : 0 < h := by norm_num [h]
  rw [rate, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hh, abs_of_pos beta_pos]

theorem rate_re (z : ℂ) : (rate z).re = π * (h - z.re / beta) := by
  simp [rate, Complex.mul_re]

variable (F : Spectrum μ)

def normalized : Waves μ where
  weight := F.weight
  exponent y := rate (F.width y)
  integrable := F.integrable
  measurable := by
    have hm := F.measurable
    unfold rate
    fun_prop
  bound := π * (h + F.upper / beta)
  nonneg := by
    have hh : 0 < h := by norm_num [h]
    have hu := F.upper_pos
    have hb := beta_pos
    positivity
  bounded y := (rate_norm _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (F.norm_upper y) beta_pos.le)) Real.pi_pos.le)

theorem normalized_eq (t : ℝ) :
    F.normalized.profile t = Real.exp (π*h*t) * (F.profile (t / beta)).re := by
  have he : F.normalized.moment 0 t =
      (Real.exp (π*h*t) : ℂ) * F.profile (t / beta) := by
    rw [Waves.moment, profile, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [Waves.term, Waves.coeff, normalized, wave, rate]
    rw [pow_zero, one_mul, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [Waves.profile, he, Complex.re_ofReal_mul]

theorem normalized_mass : F.normalized.absMoment 0 = F.mass := by
  simp [Waves.absMoment, Waves.coeff, normalized, mass]

theorem dual_mass : F.dual.mass ≤ F.lower⁻¹ * F.mass := by
  unfold mass
  rw [← integral_const_mul]
  refine integral_mono F.dual.integrable.norm (F.integrable.norm.const_mul _) ?_
  intro y
  change ‖(F.width y)⁻¹ * F.weight y‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (F.inv_bound y) (norm_nonneg _)

end Spectrum

end
end TriangularVortexLattices.ExactCertificates
