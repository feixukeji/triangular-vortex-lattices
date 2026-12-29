import Vortex.Duality
import ExactCertificates.Spectrum
import Mathlib

noncomputable section
open SQ SQ.Torus TriangularVortexLattices.ExactCertificates
open scoped Real FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

namespace Vortex

private lemma radial_fourier {P : 𝓢(Plane, ℂ)} (hr : Function.IsRadial (P : Plane → ℂ)) :
    Function.IsRadial ⇑(𝓕 P : 𝓢(Plane, ℂ)) := by
  rw [SchwartzMap.fourier_coe, Function.isRadial_iff_comp_linearIsometryEquiv]
  intro g
  funext x
  rw [Function.comp_apply, ← Real.fourier_comp_linearIsometry,
    (Function.isRadial_iff_comp_linearIsometryEquiv _).mp hr g]

/-- Evaluate profiles of the squared radius along the positive real axis. -/
private def ray (s : ℝ) : Plane := toPlane (Real.sqrt s : ℂ)

private lemma continuous_ray : Continuous ray :=
  toPlane.continuous.comp (Complex.continuous_ofReal.comp Real.continuous_sqrt)

private lemma norm_ray (s : ℝ) : ‖ray s‖ = Real.sqrt s := by
  rw [ray, LinearIsometryEquiv.norm_map, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private lemma eval_ray {P : 𝓢(Plane, ℂ)} (hr : Function.IsRadial (P : Plane → ℂ)) (x : Plane) :
    P (ray (‖x‖ ^ 2)) = P x := by
  apply hr
  simp only [norm_ray, Real.sqrt_sq (norm_nonneg x)]

private lemma decay_ray (P : 𝓢(Plane, ℂ)) :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → |(P (ray s)).re| ≤ C / (1 + s) ^ 2 := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 P + 2 * SchwartzMap.seminorm ℝ 2 0 P +
    SchwartzMap.seminorm ℝ 4 0 P, fun s hs => (Complex.abs_re_le_norm _).trans ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h₂ := SchwartzMap.norm_pow_mul_le_seminorm ℝ P 2 (ray s)
  have h₄ := SchwartzMap.norm_pow_mul_le_seminorm ℝ P 4 (ray s)
  rw [norm_ray, Real.sq_sqrt hs] at h₂
  rw [norm_ray, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hs] at h₄
  linarith only [SchwartzMap.norm_le_seminorm ℝ P (ray s), h₂, h₄]

private def schwartzRealPair (P : 𝓢(Plane, ℂ)) (hr : Function.IsRadial (P : Plane → ℂ)) :
    RadialPair where
  f s := (P (ray s)).re
  g s := (𝓕 P (ray s)).re
  cont_f := Complex.continuous_re.comp (P.continuous.comp continuous_ray)
  cont_g := Complex.continuous_re.comp ((𝓕 P).continuous.comp continuous_ray)
  decay_f := decay_ray P
  decay_g := decay_ray (𝓕 P)
  fourier ξ := by
    simp_rw [eval_ray hr, eval_ray (radial_fourier hr)]
    exact Spectrum.fourier_realpart P.integrable hr.even ξ

private lemma hasSum_re_im_mul {f g : Label → ℂ} {a b : ℂ}
    (ha : HasSum (fun k => ((f k).re : ℂ) * g k) a)
    (hb : HasSum (fun k => ((f k).im : ℂ) * g k) b) :
    HasSum (fun k => f k * g k) (a + Complex.I * b) := by
  refine (ha.add (hb.mul_left Complex.I)).congr_fun fun k => ?_
  rw [← mul_assoc, mul_comm Complex.I, ← add_mul, Complex.re_add_im]

set_option maxHeartbeats 500000 in
/-- Proposition 2.1 for complex radial Schwartz functions, with arbitrary representatives
of the radii on the two lattices. -/
theorem schwartz_pairing {T : Torus} (u v : State T) {κ : ℂ}
    (hκ : ∀ m, v.phase.χ m = u.phase.χ m * Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ)))
    (P : 𝓢(Plane, ℂ)) (hr : ∀ x y : Plane, ‖x‖ = ‖y‖ → P x = P y)
    (X Y : Label → Plane) (hx : ∀ k, ‖X k‖ = ‖T.ak k‖) (hy : ∀ k, ‖Y k‖ = ‖κ + T.ak k‖) :
    Summable (fun k => P (X k) * PA u.u v.u k) ∧
    Summable (fun k => 𝓕 P (Y k) * (‖A12 κ hκ u.u v.u k‖^2 : ℝ)) ∧
    (∑' k, P (X k) * PA u.u v.u k) = ∑' k, 𝓕 P (Y k) * (‖A12 κ hκ u.u v.u k‖^2 : ℝ) := by
  have pair (Q : 𝓢(Plane, ℂ)) (hq : Function.IsRadial (Q : Plane → ℂ)) :
      ∃ z : ℂ, HasSum (fun k => ((Q (X k)).re : ℂ) * PA u.u v.u k) z ∧
        HasSum (fun k => ((𝓕 Q (Y k)).re : ℂ) * (‖A12 κ hκ u.u v.u k‖^2 : ℝ)) z := by
    obtain ⟨hs, ht, he⟩ := identity_P κ hκ (schwartzRealPair Q hq) u.u v.u
    simp only [schwartzRealPair, sk, ← hx, ← hy, eval_ray hq, eval_ray (radial_fourier hq)]
      at hs ht he
    refine ⟨_, hs.hasSum, ?_⟩
    rw [he]
    simpa only [Complex.ofReal_mul] using Complex.hasSum_ofReal.mpr ht.hasSum
  obtain ⟨a, ha, ha'⟩ := pair P (fun {_ _} h => hr _ _ h)
  -- Taking the real part after multiplication by -i extracts the imaginary part.
  obtain ⟨b, hb, hb'⟩ := pair (-Complex.I • P) (by
    intro x y h
    rw [smul_apply, smul_apply, hr x y h])
  simp only [FourierTransform.fourier_smul, smul_apply, smul_eq_mul, neg_mul, Complex.neg_re,
    Complex.I_mul_re, neg_neg] at hb hb'
  have hX := hasSum_re_im_mul ha hb
  have hY := hasSum_re_im_mul ha' hb'
  exact ⟨hX.summable, hY.summable, hX.tsum_eq.trans hY.tsum_eq.symm⟩

end Vortex

