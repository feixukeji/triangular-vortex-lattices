import ExactIntegration.QuadratureDisk
import ExactCertificates.Rule56
import ExactCertificates.PoleMoments

/-!
# Quadrature for individual differentiated waves

We use the dyadic 56-node rule with verified moment defects. Its per-panel
error factor is 10⁻³⁴, also covering the small rounding of nodes and weights.
-/

noncomputable section
namespace TriangularVortexLattices.ExactCertificates.Quadrature
open MeasureTheory Metric Spectrum
open scoped Real

open Pole

def poleAmplitude : Order → ℝ → ℂ → ℂ
  | .simple, _, _ => (π:ℂ)*Complex.I
  | .double, u, y => -(π:ℂ)^2 * (u-y)

def coefficient (j : Order) (a : ℂ) (u n : ℝ) (y : ℂ) :=
  a * Complex.exp ((π:ℂ) * Complex.I * (u-y) * n) * poleAmplitude j u y

def waveWidth (dual : Bool) (y : ℂ) := if dual then (width y)⁻¹ else width y
def waveAmplitude (dual : Bool) (y : ℂ) := if dual then (width y)⁻¹ else 1

/-- Order k derivative in the radial variable t, as a function of frequency y. -/
def jetWave (dual : Bool) (j : Order) (a : ℂ) (u n t : ℝ) (k : ℕ) (y : ℂ) :=
  rate (waveWidth dual y)^k * (waveAmplitude dual y * coefficient j a u n y) *
    Complex.exp (rate (waveWidth dual y) * t)

def poleMajorant : ℝ := π + π^2 * (15/18 + 1/36)
def growth : ℝ := Real.exp (π / 36 * 85)
def waveMajorant (dual : Bool) (k : ℕ) : ℝ :=
  if dual then 4 * 16^k else growth * 3^k

def diskBound (dual : Bool) (k : ℕ) : ℝ :=
  poleMajorant * growth * waveMajorant dual k

theorem diskBound_nonneg (dual : Bool) (k : ℕ) : 0 ≤ diskBound dual k := by
  cases dual <;> simp only [diskBound, waveMajorant, poleMajorant, growth,
    Bool.false_eq_true, ite_false, ite_true] <;> positivity

variable {u n t c : ℝ} {y : ℂ}

theorem poleAmplitude_real (j : Order) (u y : ℝ) :
    poleAmplitude j u y = amplitude j u y := by
  cases j <;> simp [poleAmplitude, amplitude]

theorem poleAmplitude_bound (j : Order) (hc : 0 ≤ c) (hcu : c ≤ u) (hu : u ≤ 15/18)
    (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    ‖poleAmplitude j u y‖ ≤ poleMajorant := by
  have hπ := Real.pi_pos
  cases j with
  | simple =>
    simp only [poleAmplitude, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, poleMajorant]
    exact le_add_of_nonneg_right (by positivity)
  | double =>
    have hb : ‖(u:ℂ)-y‖ ≤ 15/18 + 1/36 := by
      rw [← dist_eq_norm]
      apply (dist_triangle _ (c:ℂ) _).trans
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcu), dist_comm _ y]
      exact add_le_add (by linarith) (mem_closedBall.mp hy)
    rw [poleAmplitude, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, poleMajorant]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans (le_add_of_nonneg_left hπ.le)

theorem coefficient_bound (j : Order) (a : ℂ) (hc : 0 ≤ c) (hcu : c ≤ u)
    (hu : u ≤ 15/18) (hn : 0 ≤ n) (hn' : n ≤ 85)
    (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    ‖coefficient j a u n y‖ ≤ ‖a‖ * growth * poleMajorant := by
  have he : ‖Complex.exp ((π:ℂ) * Complex.I * (u-y) * n)‖ ≤ growth := by
    rw [Complex.norm_exp, growth, Real.exp_le_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, zero_mul, mul_zero,
      sub_zero, zero_sub, add_zero, mul_one, mul_neg, neg_neg]
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (disk_im hy)).2 Real.pi_pos.le
    exact mul_le_mul (by linarith) hn' hn (by positivity)
  rw [coefficient, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    (poleAmplitude_bound j hc hcu hu hy) (norm_nonneg _)
    (by unfold growth; positivity)

theorem wave_bound (dual : Bool) (k : ℕ) (hc : |c| ≤ 15/18) (ht : 0 ≤ t) (ht' : t ≤ 85)
    (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    ‖rate (waveWidth dual y)‖^k * ‖waveAmplitude dual y‖ *
      ‖Complex.exp (rate (waveWidth dual y) * t)‖ ≤ waveMajorant dual k := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  cases dual
  · change ‖rate (width y)‖^k * ‖(1:ℂ)‖ * Real.exp ((rate (width y)).re * t) ≤ growth * 3^k
    rw [norm_one, mul_one, mul_comm growth]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (direct_norm hc hy) _)
      (Real.exp_le_exp.mpr (mul_le_mul (direct_re hy) ht' ht (by positivity)))
      (Real.exp_pos _).le (by positivity)
  · change ‖rate (width y)⁻¹‖^k * ‖(width y)⁻¹‖ * Real.exp ((rate (width y)⁻¹).re * t) ≤ 4 * 16^k
    rw [mul_comm (4:ℝ)]
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (transformed_re hc hy).le ht))).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (transformed_norm hy) _)
      (amplitude_bound hy) (norm_nonneg _) (by positivity)

theorem jetWave_bound (dual : Bool) (j : Order) (a : ℂ) (k : ℕ) (hc : 0 ≤ c)
    (hcu : c ≤ u) (hu : u ≤ 15/18) (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85)
    (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    ‖jetWave dual j a u n t k y‖ ≤ ‖a‖ * diskBound dual k := by
  have h := wave_bound dual k ((abs_of_nonneg hc).trans_le (hcu.trans hu)) ht ht' hy
  have h' := coefficient_bound j a hc hcu hu hn hn' hy
  rw [jetWave, norm_mul, norm_mul, norm_pow, norm_mul]
  convert mul_le_mul h' h (by positivity)
    (by unfold growth poleMajorant; positivity) using 1
  · ring
  · unfold diskBound
    ring

theorem jetWave_diff (dual : Bool) (j : Order) (a : ℂ) (u n t : ℝ) (k : ℕ)
    (hy : y ∈ closedBall (c:ℂ) (1/36)) :
    DifferentiableAt ℂ (jetWave dual j a u n t k) y := by
  have hw : DifferentiableAt ℂ width y := by unfold width; fun_prop
  have hi : DifferentiableAt ℂ (fun z => (width z)⁻¹) y := hw.inv (width_nonzero hy)
  have hz : DifferentiableAt ℂ (waveWidth dual) y := by cases dual; exact hw; exact hi
  have ha : DifferentiableAt ℂ (waveAmplitude dual) y := by
    cases dual; exact differentiableAt_const _; exact hi
  have hp : DifferentiableAt ℂ (poleAmplitude j u) y := by cases j <;> unfold poleAmplitude <;> fun_prop
  unfold jetWave coefficient rate
  fun_prop

def sample (c : ℝ) (f : ℂ → ℂ) :=
  ∑ i ∈ Finset.range 56, ((1/72 * w i : ℝ) : ℂ) * f ((c + 1/72 * x i : ℝ) : ℂ)

theorem jetWave_panel (dual : Bool) (j : Order) (a : ℂ) (k : ℕ) (hc : 0 ≤ c)
    (hcu : c ≤ u) (hu : u ≤ 15/18) (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85) :
    ‖(∫ y in c-1/72..c+1/72, jetWave dual j a u n t k y) -
      sample c (jetWave dual j a u n t k)‖ ≤ ‖a‖ * diskBound dual k / 10^34 :=
  panel (fun _ hy => jetWave_diff _ _ _ _ _ _ _ hy)
    (fun _ hy => jetWave_bound _ _ _ _ hc hcu hu hn hn' ht ht' hy)

end TriangularVortexLattices.ExactCertificates.Quadrature
