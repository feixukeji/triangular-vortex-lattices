import ExactEnergy.AttractiveBand
import Vortex.Weights
import Vortex.Gaussian

/-!
# Constructing the radial correction for strict attraction

The transform of the correction is the damped square of the band
interpolation error. The cross term and the square are integral
superpositions of complex Gaussians. This gives a genuine Fourier pair,
as well as quantitative bounds on both sides.
-/

open SQ MeasureTheory Set Filter Topology
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates
open scoped Real ComplexConjugate FourierTransform
noncomputable section
namespace Vortex.Attractive

private lemma decay_sub {f g : ℝ → ℝ}
    (hf : ∃ C, ∀ x, 0 ≤ x → |f x| ≤ C / (1 + x)^2)
    (hg : ∃ C, ∀ x, 0 ≤ x → |g x| ≤ C / (1 + x)^2) :
    ∃ C, ∀ x, 0 ≤ x → |f x - g x| ≤ C / (1 + x)^2 := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  exact ⟨A+B,fun x hx => (abs_sub _ _).trans ((add_le_add (hA x hx) (hB x hx)).trans_eq
    (add_div _ _ _).symm)⟩

private lemma phase_int (P : RadialPair) (ξ : Plane) :
    Integrable (fun x : Plane => Complex.exp (↑(-2 * π * inner ℝ x ξ) * Complex.I) •
      (P.f (‖x‖ ^ 2) : ℂ)) := by
  have hi := integrable_of_quadDecay P.continuous_plane_f (quadDecay_radial P.decay_f)
  exact hi.bdd_mul (show Continuous (fun x : Plane =>
    Complex.exp (↑(-2 * π * inner ℝ x ξ) * Complex.I)) by fun_prop).aestronglyMeasurable
      (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)

private def subtract (P Q : RadialPair) : RadialPair where
  f x := P.f x - Q.f x
  g x := P.g x - Q.g x
  cont_f := P.cont_f.sub Q.cont_f
  cont_g := P.cont_g.sub Q.cont_g
  decay_f := decay_sub P.decay_f Q.decay_f
  decay_g := decay_sub P.decay_g Q.decay_g
  fourier ξ := by
    rw [Complex.ofReal_sub,← P.fourier,← Q.fourier]
    simp only [Real.fourier_eq', Complex.ofReal_sub, smul_sub]
    exact integral_sub (phase_int P ξ) (phase_int Q ξ)

def width (a y : ℝ) : ℂ := (beta : ℂ) * (a - (y : ℂ) * Complex.I)

lemma width_re (a y : ℝ) : (width a y).re = beta * a := by
  simp [width, Complex.mul_re]

lemma width_upper (a : ℝ) {y d : ℝ} (hy : |y| ≤ d) :
    ‖width a y‖ ≤ √(beta^2 * (a^2 + d^2)) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  have he : ‖width a y‖^2 = beta^2 * (a^2 + y^2) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [width, Complex.mul_re, Complex.mul_im]
    ring
  rw [Real.le_sqrt (norm_nonneg _) (by positivity),he]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

def cross : Spectrum bandMeasure where
  weight := bandWeight
  width y := width (9/2) (clip y)
  integrable := weight_integrable
  measurable := by unfold width clip; fun_prop
  lower := beta * (9/2)
  upper := √(beta^2 * ((9/2)^2 + 1^2))
  lower_pos := mul_pos beta_pos (by norm_num)
  upper_pos := by have hb := beta_pos; positivity
  re_lower y := (width_re _ _).ge
  norm_upper y := width_upper _ (clip_le y)

private lemma weight_conj_integrable : Integrable (fun y => conj (bandWeight y)) bandMeasure := by
  refine weight_integrable.norm.mono' ?_ (Eventually.of_forall fun y => by simp)
  exact Complex.continuous_conj.comp_aestronglyMeasurable weight_integrable.aestronglyMeasurable

set_option maxHeartbeats 500000 in
def square : Spectrum (bandMeasure.prod bandMeasure) where
  weight y := bandWeight y.1 * conj (bandWeight y.2)
  width y := width 2 (clip y.1 - clip y.2)
  integrable := by
    have h := weight_integrable.mul_prod weight_conj_integrable
    exact h
  measurable := by unfold width clip; fun_prop
  lower := beta * 2
  upper := √(beta^2 * (2^2 + 2^2))
  lower_pos := mul_pos beta_pos (by norm_num)
  upper_pos := by have hb := beta_pos; positivity
  re_lower y := (width_re _ _).ge
  norm_upper y := width_upper _ ((abs_sub _ _).trans
    ((add_le_add (clip_le y.1) (clip_le y.2)).trans_eq (by norm_num)))

lemma cross_wave (x y : ℝ) :
    Spectrum.wave (width (9/2) (clip y)) x =
      (G ((9/2)*beta) x : ℂ) * osc (beta*x) y := by
  unfold Spectrum.wave width G osc
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma square_wave (x y z : ℝ) :
    Spectrum.wave (width 2 (clip y - clip z)) x =
      (G (2*beta) x : ℂ) * (osc (beta*x) y * conj (osc (beta*x) z)) := by
  unfold Spectrum.wave width G osc
  rw [Complex.ofReal_exp, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

lemma cross_profile (x : ℝ) :
    cross.profile x = (G ((9/2)*beta) x : ℂ) * P (beta * x) := by
  rw [Spectrum.profile,P,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change bandWeight y * Spectrum.wave (width (9/2) (clip y)) x = _
  rw [cross_wave,mul_left_comm]

lemma square_profile (x : ℝ) :
    square.profile x = (G (2*beta) x : ℂ) * (P (beta*x) * conj (P (beta*x))) := by
  let f (y : ℝ) := bandWeight y * osc (beta*x) y
  have he : (∫ p, f p.1 * conj (f p.2) ∂bandMeasure.prod bandMeasure) =
      P (beta*x) * conj (P (beta*x)) := by
    rw [integral_prod_mul f (fun y => conj (f y)),integral_conj]
    rfl
  rw [Spectrum.profile,← he,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change (bandWeight p.1 * conj (bandWeight p.2)) *
    Spectrum.wave (width 2 (clip p.1 - clip p.2)) x = _
  rw [square_wave]
  simp only [f,map_mul]
  ring

lemma square_mass : square.mass ≤ 1.001^2 := by
  have he : square.mass = (∫ y, ‖bandWeight y‖ ∂bandMeasure)^2 := by
    unfold Spectrum.mass
    change (∫ y, ‖bandWeight y.1 * conj (bandWeight y.2)‖ ∂bandMeasure.prod bandMeasure) = _
    simp only [norm_mul, Complex.norm_conj]
    rw [integral_prod_mul (fun y => ‖bandWeight y‖) (fun y => ‖bandWeight y‖),sq]
  rw [he]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) mass_weight _

/-- The correction pair in the convention h, Fourier transform of h. -/
def correction : RadialPair :=
  (subtract (subtract (gaussianPair (7*beta) (mul_pos (by norm_num) beta_pos)) cross.radialPair)
    (subtract cross.radialPair square.radialPair)).swap

lemma correction_f (x : ℝ) :
    correction.f x = (7*beta)⁻¹ * G (7*beta)⁻¹ x -
      2 * (cross.dual.profile x).re + (square.dual.profile x).re := by
  change (7*beta)⁻¹ * G (7*beta)⁻¹ x - (cross.dual.profile x).re -
    ((cross.dual.profile x).re - (square.dual.profile x).re) = _
  ring

lemma correction_g (x : ℝ) :
    correction.g x = G (2*beta) x * ‖(target (beta*x) : ℂ) - P (beta*x)‖^2 := by
  have he : G (7*beta) x = G (2*beta) x * (target (beta*x) * target (beta*x)) := by
    unfold G target
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hf : G (9/2*beta) x = G (2*beta) x * target (beta*x) := by
    unfold G target
    rw [← Real.exp_add]
    congr 1
    ring
  change G (7*beta) x - (cross.profile x).re -
    ((cross.profile x).re - (square.profile x).re) = _
  rw [he,cross_profile,square_profile,hf,Complex.mul_conj,Complex.sq_norm,Complex.normSq_sub,
    Complex.normSq_ofReal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re]
  ring

lemma correction_g_nonneg (x : ℝ) : 0 ≤ correction.g x := by
  rw [correction_g]
  exact mul_nonneg (G_pos _ _).le (sq_nonneg _)

lemma correction_g_le {x : ℝ} (hx : 0 ≤ x) : correction.g x ≤ 125 * nodeWeight x := by
  rw [correction_g]
  by_cases he : x = 0
  · have h : P 0 = (target 0 : ℂ) := by simpa using P_integer 0 le_rfl
    simp [he,h]
  rw [nodeWeight,ite_eq_right he]
  have hg : G (2 * beta) x ≤ G ((17/50)*beta) x := G_anti hx
    (mul_le_mul_of_nonneg_right (by norm_num) beta_pos.le)
  refine (mul_le_mul hg (interpolation_gap (mul_nonneg beta_pos.le hx))
    (sq_nonneg _) (G_pos _ _).le).trans_eq ?_
  ring

end Vortex.Attractive
end
