import Vortex.Spectrum
import ExactEnergy.Submean

/-!
# Spectral form of the two-particle bound

Magnetic translation changes the central character of the state. Parseval
for the two characters expands the cell correlation, and integrating against
a Gaussian produces the spectrum at the new width.
-/

noncomputable section
open SQ SQ.Torus MeasureTheory Set TriangularVortexLattices.ExactEnergy
open scoped Real ComplexConjugate InnerProductSpace
namespace Vortex

variable {T : Torus}

/-- Translation by `y` preserves the cocycle and twists the boundary character. -/
private def shiftedPhase (p : T.Phase) (y : ℂ) : T.Phase where
  χ m := p.χ m * Complex.exp (2 * π * Complex.I * crs (T.lat m) y)
  norm m := by rw [norm_mul, p.norm, norm_cexp_two_pi, one_mul]
  cocycle m n := by
    dsimp only
    rw [T.lat_add, crs_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    rw [mul_mul_mul_comm, p.cocycle m n]
    ring

private lemma crs_eq_inner (a y : ℂ) : crs a y = ⟪Complex.I * a, y⟫_ℝ := by
  rw [Complex.inner, mul_comm y]
  simp [crs, mul_assoc]

/-- Fourier transform of the damping Gaussian in the symplectic convention. -/
lemma integral_gaussian_crs (a : ℂ) {s : ℝ} (hs : 0 < s) :
    (∫ y : ℂ, Complex.exp (2 * π * Complex.I * crs a y) *
      (Real.exp (-(π / s) * ‖y‖ ^ 2) : ℂ)) =
      ((s * Real.exp (-(π * s * ‖a‖ ^ 2)) : ℝ) : ℂ) := by
  have hc : 0 < (((π / s : ℝ) : ℂ)).re := div_pos Real.pi_pos hs
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hc
    (2 * π * Complex.I) (Complex.I * a)
  have hdim : ((Module.finrank ℝ ℂ : ℂ) / 2) = 1 := by
    rw [Complex.finrank_real_complex]
    norm_num
  rw [hdim, Complex.cpow_one, norm_mul, Complex.norm_I, one_mul] at h
  calc
    _ = ∫ y : ℂ, Complex.exp (-((π / s : ℝ) : ℂ) * (‖y‖ : ℂ) ^ 2 +
          (2 * π * Complex.I) * (⟪Complex.I * a, y⟫_ℝ : ℂ)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [crs_eq_inner, Complex.ofReal_exp, mul_comm, ← Complex.exp_add]
        push_cast
        rfl
    _ = _ := by
      rw [h, Complex.ofReal_mul, Complex.ofReal_exp]
      have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      push_cast
      rw [show (π : ℂ) / (π / (s : ℂ)) = s by field_simp]
      congr 2
      rw [mul_pow, Complex.I_sq]
      field_simp
      ring

lemma correlation_eq_shift {p : T.Phase} (u : Sp p) (y : ℂ) :
    correlation u y = cellAvg T.ω (fun z => ‖u.fn (z - y)‖ ^ 2 * ‖u.fn z‖ ^ 2) := by
  let f : ℂ → ℝ := fun z => ‖u.fn (z - y)‖ ^ 2 * ‖u.fn z‖ ^ 2
  have hp (k : Fin 2 → ℤ) (z : ℂ) : ‖u.fn (z - T.lat k)‖ = ‖u.fn z‖ :=
    V_norm_periodic p.norm (u : T.V p.χ) _ _
  have hper (k : Fin 2 → ℤ) (z : ℂ) : (f (z - T.lat k) : ℂ) = (f z : ℂ) := by
    unfold f
    rw [sub_right_comm z (T.lat k) y, hp, hp]
  apply Complex.ofReal_injective
  change (cellAvg T.ω (fun z => pairDensity u.fn z y) : ℂ) = (cellAvg T.ω f : ℂ)
  rw [← avg_ofReal, ← avg_ofReal, ← avg_translate (F := fun z => (f z : ℂ)) hper (y / 2)]
  congr 1
  funext z
  unfold f pairDensity
  rw [show z + y / 2 - y = z - y / 2 by ring, norm_mul, mul_pow, mul_comm]

/-- Parseval for one state and its magnetic translate. -/
theorem correlation_fourier (u : State T) (y : ℂ) :
    HasSum (fun k : Label => ((G 1 (sk T k) * q u k : ℝ) : ℂ) *
      Complex.exp (2 * π * Complex.I * crs (T.ak k) y)) (correlation u.u y : ℂ) := by
  have hχ : ∀ m, (shiftedPhase u.phase y).χ m = u.phase.χ m *
      Complex.exp (2 * π * Complex.I * crs (T.lat m) y) := fun m => rfl
  let v := W y hχ 0 u.u
  have hA (k : Label) : A v k = Complex.exp (2 * π * Complex.I * crs (T.ak k) y) * A u.u k := by
    unfold v
    rw [A_def, U_W, inner_smul_right, inner_W, T.ak_zero, add_zero, A_def]
  have hv (z : ℂ) : ‖v.fn z‖ = ‖u.u.fn (z - y)‖ := by
    change ‖magTrans (y + T.ak 0) u.u.fn z‖ = _
    rw [T.ak_zero, add_zero, norm_magTrans]
  have hp := parseval v u.u
  simp_rw [hv] at hp
  rw [correlation_eq_shift]
  refine hp.congr_fun fun k => ?_
  rw [hA, mul_assoc _ (A u.u k) (conj (A u.u k)), Complex.mul_conj', G, mul_one, q]
  push_cast
  ring

lemma correlation_zero (u : State T) : correlation u.u 0 = spectrum u (G 1) := by
  rw [correlation_eq_shift, contact_parseval]
  simp [density]

private def corrTerm (u : State T) (s : ℝ) (k : Label) (y : ℂ) : ℂ :=
  ((G 1 (sk T k) * q u k : ℝ) : ℂ) * (Complex.exp (2 * π * Complex.I * crs (T.ak k) y) *
    (Real.exp (-(π / s) * ‖y‖ ^ 2) : ℂ))

private lemma norm_corrTerm (u : State T) (s : ℝ) (k : Label) (y : ℂ) :
    ‖corrTerm u s k y‖ = (G 1 (sk T k) * q u k) * Real.exp (-(π / s) * ‖y‖ ^ 2) := by
  rw [corrTerm, norm_mul, norm_mul, norm_cexp_two_pi, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (G_pos _ _).le (q_bounds u k).1),
    Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma integral_corrTerm (u : State T) {s : ℝ} (hs : 0 < s) (k : Label) :
    (∫ y : ℂ, corrTerm u s k y) = ((s * (G (s + 1) (sk T k) * q u k) : ℝ) : ℂ) := by
  unfold corrTerm
  rw [integral_const_mul, integral_gaussian_crs _ hs, ← Complex.ofReal_mul]
  congr 1
  have h : G (s + 1) (sk T k) =
      G 1 (sk T k) * Real.exp (-(π * s * ‖T.ak k‖ ^ 2)) := by
    rw [G, G, ← Real.exp_add, sk]
    congr 1
    ring
  rw [h]
  ring

/-- Exact Gaussian transform of the cell correlation. The exchange of infinite
sum and integral follows from the absolute sum of integrated norms. -/
theorem integral_correlation (u : State T) {s : ℝ} (hs : 0 < s) :
    (∫ y : ℂ, correlation u.u y * Real.exp (-(π / s) * ‖y‖ ^ 2)) =
      s * spectrum u (G (s + 1)) := by
  have hc := div_pos Real.pi_pos hs
  have hi (k : Label) : Integrable (corrTerm u s k) := by
    refine ((integrable_gaussian_complex hc).const_mul (G 1 (sk T k) * q u k)).mono' ?_ ?_
    · unfold corrTerm crs
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact Filter.Eventually.of_forall fun y => (norm_corrTerm u s k y).le
  have hsumm : Summable (fun k => ∫ y : ℂ, ‖corrTerm u s k y‖) := by
    simp_rw [norm_corrTerm, integral_const_mul]
    exact (summable_Gq u zero_lt_one).mul_right _
  have hsum := hasSum_integral_of_summable_integral_norm hi hsumm
  have heq (y : ℂ) : (∑' k, corrTerm u s k y) =
      ((correlation u.u y * Real.exp (-(π / s) * ‖y‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    have h := (correlation_fourier u y).mul_right (Real.exp (-(π / s) * ‖y‖ ^ 2) : ℂ)
    simpa only [corrTerm, mul_assoc] using h.tsum_eq
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, spectrum, ← tsum_mul_left, Complex.ofReal_tsum]
  simp_rw [integral_corrTerm u hs, heq] at hsum
  exact hsum.tsum_eq.symm

/-- The Gaussian lower bound of §4.2 on the entire reciprocal lattice. -/
theorem gaussian_spectrum_lower (u : State T) {σ : ℝ} (hσ : 1 < σ) :
    2 / (1 + σ) * spectrum u (G 1) ≤ spectrum u (G σ) := by
  have h := gaussian_correlation_sigma u.u hσ
  rw [correlation_zero, integral_correlation u (sub_pos.mpr hσ), sub_add_cancel,
    mul_assoc] at h
  exact le_of_mul_le_mul_left h (sub_pos.mpr hσ)

end Vortex
end
