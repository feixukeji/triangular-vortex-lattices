import ExactCertificates.Band
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cancellation of pole singularities by spectral integration

The identities are polynomially cleared, so they hold at the center as
well. The integrals remain smooth there by the derivative bounds in Band.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real FourierTransform ComplexConjugate

namespace Pole

def phase (y t : ℝ) := Complex.exp ((π:ℂ) * Complex.I * y * t)

theorem norm_phase (y t : ℝ) : ‖phase y t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem phase_mul (u y n t : ℝ) :
    phase (u-y) n * phase y t = phase u n * phase y (t-n) := by
  unfold phase
  rw [← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_add (u n t : ℝ) : phase u n * phase u (t-n) = phase u t := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_deriv (x t : ℝ) :
    HasDerivAt (fun y => phase y x) ((π:ℂ)*Complex.I*x*phase t x) t := by
  have h := ((((hasDerivAt_id' t).ofReal_comp.const_mul
    ((π:ℂ)*Complex.I)).mul_const (x:ℂ)).cexp)
  apply h.congr_deriv
  unfold phase
  push_cast
  ring

theorem simple_integral (u x : ℝ) :
    (∫ y in (0:ℝ)..u, (π:ℂ)*Complex.I*phase y x) * x = phase u x - 1 := by
  rw [← intervalIntegral.integral_mul_const]
  have hd (y : ℝ) : HasDerivAt (fun t => phase t x)
      ((π:ℂ)*Complex.I*phase y x*x) y :=
    (phase_deriv x y).congr_deriv (by ring)
  have hc : Continuous fun y : ℝ => (π:ℂ)*Complex.I*phase y x*x := by unfold phase; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (hc.intervalIntegrable 0 u)]
  simp [phase]

private theorem double_deriv (u x y : ℝ) :
    HasDerivAt (fun t => (1 + (π:ℂ) * Complex.I * (u-t:ℝ) * x) * phase t x)
      (-(π:ℂ)^2 * (u-y:ℝ) * phase y x * (x:ℂ)^2) y := by
  have h := ((((((hasDerivAt_id' y).const_sub u).ofReal_comp.const_mul
    ((π:ℂ)*Complex.I)).mul_const (x:ℂ)).const_add 1).mul (phase_deriv x y))
  apply h.congr_deriv
  simp only [Complex.ofReal_neg, Complex.ofReal_one]
  linear_combination (π:ℂ)^2 * (u-y:ℝ) * phase y x * (x:ℂ)^2 * Complex.I_mul_I

theorem double_integral (u x : ℝ) :
    (∫ y in (0:ℝ)..u, -(π:ℂ)^2*(u-y:ℝ)*phase y x) * (x:ℂ)^2 =
      phase u x - 1 - (π:ℂ)*Complex.I*u*x := by
  rw [← intervalIntegral.integral_mul_const]
  have hc : Continuous fun y : ℝ => -(π:ℂ)^2 * (u-y:ℝ) * phase y x * (x:ℂ)^2 := by
    have hp : Continuous fun y => phase y x :=
      continuous_iff_continuousAt.mpr fun y => (phase_deriv x y).continuousAt
    have hi : Continuous fun y : ℝ => ((u-y:ℝ):ℂ) := by fun_prop
    exact ((continuous_const.mul hi).mul hp).mul continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => double_deriv u x y)
    (hc.intervalIntegrable 0 u)]
  simp [phase]
  ring

/-- The two pole orders in the paper. -/
inductive Order where
  | simple | double
  deriving DecidableEq

def amplitude : Order → ℝ → ℝ → ℂ
  | .simple, _, _ => (π:ℂ)*Complex.I
  | .double, u, y => -(π:ℂ)^2 * (u-y:ℝ)

def density (j : Order) (a : ℂ) (u n : ℝ) : ℝ → ℂ :=
  (Ioc 0 u).indicator (fun y => a * phase (u-y) n * amplitude j u y)

theorem amplitude_continuous (j : Order) (u : ℝ) : Continuous (amplitude j u) := by
  cases j <;> unfold amplitude <;> fun_prop

theorem density_int (j : Order) (a : ℂ) (u n : ℝ) : Integrable (density j a u n) := by
  unfold density
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  have hc : Continuous (fun y : ℝ => a * phase (u-y) n * amplitude j u y) := by
    have ha := amplitude_continuous j u
    unfold phase
    fun_prop
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

def freq (y : ℝ) := max 0 (min y (15/18))

theorem freq_bounds (y : ℝ) : |freq y| ≤ 15/18 := by
  unfold freq
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (min_le_right _ _)

theorem density_eval (j : Order) (a : ℂ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 15/18)
    (n t : ℝ) :
    (∫ y, density j a u n y * phase (freq y) t) =
      a * phase u n * ∫ y in (0:ℝ)..u, amplitude j u y * phase y (t-n) := by
  unfold density
  simp_rw [← Set.indicator_mul_left _ _ (fun y => phase (freq y) t)]
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hu,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
  have he : freq y = y := by rw [freq, min_eq_left (hy.2.trans hu'), max_eq_right hy.1.le]
  rw [he]
  have h := phase_mul u y n t
  linear_combination a * amplitude j u y * h


theorem density_simple (a : ℂ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 15/18)
    (n t : ℝ) :
    (∫ y, density .simple a u n y * phase (freq y) t) * (t-n:ℝ) =
      a*phase u t - a*phase u n := by
  rw [density_eval _ _ hu hu', mul_assoc]
  simp only [amplitude]
  rw [ simple_integral, mul_sub, mul_one,
    mul_assoc, phase_add]

theorem density_double (a : ℂ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 15/18)
    (n t : ℝ) :
    (∫ y, density .double a u n y * phase (freq y) t) * ((t-n:ℝ):ℂ)^2 =
      a*phase u t - a*phase u n - a*((π:ℂ)*Complex.I*u*phase u n)*(t-n:ℝ) := by
  rw [density_eval _ _ hu hu', mul_assoc]
  simp only [amplitude]
  rw [ double_integral,
    mul_sub, mul_sub, mul_one, mul_assoc a (phase u n), phase_add]
  ring

variable {ι : Type*} [Fintype ι]

/-- One representative from each pair of complex conjugate frequencies.
An optional zero frequency represents the constant term. -/
structure Expansion (ι : Type*) [Fintype ι] where
  a : ι → ℂ
  u : ι → ℝ
  nonneg : ∀ i, 0 ≤ u i
  upper : ∀ i, u i ≤ 15/18

namespace Expansion

variable (E : Expansion ι)

def value (t : ℝ) := (∑ i, E.a i * phase (E.u i) t).re

def spectrum (j : Order) (n : ℝ) : Band (volume : Measure ℝ) where
  weight y := ∑ i, density j (E.a i) (E.u i) n y
  integrable := integrable_finsetSum _ (fun i _ => density_int _ _ _ _)
  freq := freq
  measurable := by unfold freq; fun_prop
  bound := freq_bounds

def column (j : Order) (n : ℝ) := (E.spectrum j n).spectrum.normalized.profile

theorem column_smooth (j : Order) (n : ℝ) (k : ℕ) : ContDiff ℝ k (E.column j n) :=
  (E.spectrum j n).spectrum.normalized.smooth k

theorem value_deriv (t : ℝ) : deriv E.value t =
    (∑ i, E.a i * ((π:ℂ) * Complex.I * E.u i * phase (E.u i) t)).re := by
  have h (i : ι) (_ : i ∈ Finset.univ) : HasDerivAt
      (fun t => E.a i * phase (E.u i) t)
      (E.a i * ((π:ℂ) * Complex.I * E.u i * phase (E.u i) t)) t := by
    have he : phase (E.u i) = (fun x => phase x (E.u i)) := by
      funext x; unfold phase; congr 1; ring
    apply HasDerivAt.const_mul
    rw [he]
    exact phase_deriv _ _
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.fun_sum h)).deriv

theorem column_eval (j : Order) (n t : ℝ) :
    E.column j n t = (∑ i, ∫ y, density j (E.a i) (E.u i) n y * phase (freq y) t).re := by
  unfold column Waves.profile Waves.moment
  have he : ∀ y, (E.spectrum j n).spectrum.normalized.term 0 t y =
      ∑ i, density j (E.a i) (E.u i) n y * phase (freq y) t := by
    intro y
    rw [Waves.term, Waves.coeff, pow_zero, one_mul]
    change (∑ i, density j (E.a i) (E.u i) n y) *
      Complex.exp (Spectrum.rate (bandWidth (freq y)) * t) = _
    rw [direct_rate, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold phase
    congr 2
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  intro i hi
  have hi : Integrable (fun y => phase (freq y) t * density j (E.a i) (E.u i) n y) := by
    refine (density_int _ _ _ _).bdd_mul ?_ (Eventually.of_forall fun y => (norm_phase _ _).le)
    exact (by unfold phase freq; fun_prop :
      Continuous (fun y => phase (freq y) t)).aestronglyMeasurable
  simpa only [mul_comm] using hi

theorem column_simple (n t : ℝ) :
    E.column .simple n t * (t-n) = E.value t - E.value n := by
  rw [column_eval, ← Complex.re_mul_ofReal, Finset.sum_mul]
  simp_rw [fun i => density_simple (E.a i) (E.nonneg i) (E.upper i) n t]
  rw [Finset.sum_sub_distrib, Complex.sub_re]
  rfl

theorem column_double (n t : ℝ) :
    E.column .double n t * (t-n)^2 =
    E.value t - E.value n - deriv E.value n * (t-n) := by
  rw [column_eval, ← Complex.re_mul_ofReal, Complex.ofReal_pow, Finset.sum_mul]
  simp_rw [fun i => density_double (E.a i) (E.nonneg i) (E.upper i) n t]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Complex.sub_re, Complex.sub_re, Complex.re_mul_ofReal, value_deriv]
  rfl

end Expansion
end Pole

end
end TriangularVortexLattices.ExactCertificates
