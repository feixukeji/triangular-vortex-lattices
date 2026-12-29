import Vortex.Coercivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform estimates for the density correlation

The elementary inequality 2s ≤ 1+s², applied to the scaled radius, gives
the sharp Cauchy–Schwarz constant directly from the first Gaussian moment.
-/
noncomputable section
open SQ SQ.Torus MeasureTheory Set Filter TriangularVortexLattices.ExactEnergy
open scoped Real Topology ComplexConjugate
namespace Vortex

variable {T : Torus}

theorem correlation_cell (u : State T) (y : ℂ) :
    correlation u.u y = cellAvg T.ω (fun z => density u z * density u (z+y)) := by
  rw [correlation_eq_shift]
  let f := fun z => density u (z-y) * density u z
  have hp (k : Label) (z : ℂ) : ‖u.u.fn (z - T.lat k)‖ = ‖u.u.fn z‖ :=
    V_norm_periodic u.phase.norm (u.u : T.V u.phase.χ) _ _
  have hper (k : Label) (z : ℂ) : (f (z - T.lat k) : ℂ) = (f z : ℂ) := by
    unfold f density
    rw [sub_right_comm z (T.lat k) y, hp, hp]
  apply Complex.ofReal_injective
  change (cellAvg T.ω f : ℂ) = _
  rw [← avg_ofReal, ← avg_ofReal, ← avg_translate (F := fun z => (f z : ℂ)) hper y]
  simp only [f, add_sub_cancel_right]

lemma wave_bound (r : ℝ) :
    ‖Complex.exp (2 * π * Complex.I * r) - 1‖ ≤ 2 * π * |r| := by
  rw [show (2 * π * Complex.I * r) = Complex.I * ((2 * π * r : ℝ) : ℂ) by push_cast; ring]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 * π)]

private theorem wave_difference (a y z : ℂ) :
    ‖Complex.exp (2 * π * Complex.I * crs a y) -
      Complex.exp (2 * π * Complex.I * crs a z)‖ ≤ 2 * π * ‖a‖ * ‖y-z‖ := by
  have he : crs a y = crs a (y-z) + crs a z := by rw [← crs_add_right,sub_add_cancel]
  have hd : |crs a (y-z)| ≤ ‖a‖ * ‖y-z‖ := by
    simpa [crs] using Complex.abs_im_le_norm (conj a * (y-z))
  rw [he, Complex.ofReal_add, mul_add, Complex.exp_add, ← sub_one_mul, norm_mul,
    norm_cexp_two_pi, mul_one, mul_assoc (2 * π)]
  exact (wave_bound _).trans (mul_le_mul_of_nonneg_left hd (by positivity))

private lemma contact_sum (u : State T) :
    HasSum (fun k => G 1 (sk T k) * q u k) (spectrum u (G 1)) :=
  (summable_Gq u one_pos).hasSum

theorem correlation_abs_le (u : State T) (y : ℂ) :
    |correlation u.u y| ≤ spectrum u (G 1) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine (correlation_fourier u y).norm_le_of_bounded (contact_sum u) fun k => ?_
  rw [norm_mul, norm_cexp_two_pi, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (G_pos _ _).le (q_bounds u k).1)]

private lemma radius_bound (r : ℝ) :
    2 * π * r ≤ Real.sqrt (2 * π) / 2 * (1 + 2 * π * r^2) := by
  let d := Real.sqrt (2*π)
  have hd : d^2 = 2*π := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ d := Real.sqrt_nonneg _
  change 2 * π * r ≤ d / 2 * (1 + 2 * π * r^2)
  rw [← hd]
  linarith only [mul_nonneg hn (sq_nonneg (d*r-1))]

theorem correlation_lipschitz (u : State T) (y z : ℂ) :
    dist (correlation u.u y) (correlation u.u z) ≤
      Real.sqrt (2*π) * spectrum u (G 1) * dist y z := by
  have hx : HasSum (fun k => sk T k * G 1 (sk T k) * q u k)
      (spectrum u (fun x => x * G 1 x)) :=
    (summable_mul_q u (summable_x_G T one_pos)).hasSum
  have hs := (((contact_sum u).add (hx.mul_left (2*π))).mul_left
    (Real.sqrt (2*π)/2)).mul_right ‖y-z‖
  rw [gaussian_first_moment, show Real.sqrt (2*π)/2 * (spectrum u (G 1) + spectrum u (G 1)) =
    Real.sqrt (2*π) * spectrum u (G 1) by ring] at hs
  rw [dist_eq_norm,dist_eq_norm,← Complex.norm_real,Complex.ofReal_sub]
  refine ((correlation_fourier u y).sub (correlation_fourier u z)).norm_le_of_bounded hs ?_
  intro k
  have hn := mul_nonneg (G_pos 1 (sk T k)).le (q_bounds u k).1
  rw [← mul_sub, norm_mul, Complex.norm_real,Real.norm_of_nonneg hn]
  refine (mul_le_mul_of_nonneg_left (wave_difference _ _ _) hn).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (radius_bound ‖T.ak k‖) (norm_nonneg (y-z))) hn).trans_eq ?_
  unfold sk
  ring

def correlationMap (u : State T) : C(ℂ, ℝ) where
  toFun := correlation u.u
  continuous_toFun := by
    have h : 0 ≤ Real.sqrt (2*π) * spectrum u (G 1) :=
      mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (one_le_contact u))
    exact (LipschitzWith.of_dist_le_mul (K := ⟨_, h⟩) (correlation_lipschitz u)).continuous

end Vortex
