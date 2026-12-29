import ExactFourier.PairSquare
import ExactFourier.PairRotation
import ExactFourier.Relative

/-!
# The fourth angular character vanishes on triangular states

A three-term projection in the relative variable transforms in the fourth
character under a sixth-turn of the centre. It vanishes with its first
derivative at the origin. The double-zero divisibility theorem then gives
the second character, incompatible with the fourth unless the projection
vanishes identically.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 700000

private def pair (u : ℂ → ℂ) (z h : ℂ) := hf u (z + h) * hf u (z - h)

/-- Three-term projection selecting the fourth character from an even function. -/
def fourthProjection (f : ℂ → ℂ) (h : ℂ) :=
  f h + triTau ^ 2 * f (triTau * h) + triTau ^ 4 * f (triTau ^ 2 * h)

private def proj (u : ℂ → ℂ) (h z : ℂ) := fourthProjection (pair u z) h

private lemma proj_entire {u : ℂ → ℂ} (hu : IsLLL u) (h : ℂ) :
    Differentiable ℂ (proj u h) := by
  have hf' : Differentiable ℂ (hf u) := hu
  unfold proj fourthProjection pair
  fun_prop

private lemma pair_translate (u : ℂ → ℂ) (a z h : ℂ) :
    pair (magTrans a u) z h = pair u (z - a) h * gauge a z ^ 2 := by
  rw [pair, pair, hf_magTrans, hf_magTrans, ← gauge_pair a z h,
    show z + h - a = z - a + h by ring,
    show z - h - a = z - a - h by ring]
  unfold gauge
  ring

private lemma proj_translate (u : ℂ → ℂ) (a h z : ℂ) :
    proj (magTrans a u) h z = proj u h (z - a) * gauge a z ^ 2 := by
  simp only [proj, fourthProjection, pair_translate]
  ring

private lemma proj_period {u : ℂ → ℂ} (h : ℂ) (a c : ℂ) (he : magTrans a u = c • u) (z : ℂ) :
    proj u h (z - a) * gauge a z ^ 2 = c ^ 2 * proj u h z := by
  rw [← proj_translate, he]
  simp only [proj, fourthProjection, pair, hf_smul]
  ring

private lemma pair_rotate {u : ℂ → ℂ} (hr : ∀ z, hf u (triTau * z) = triTau * hf u z)
    (z h : ℂ) : pair u (triTau * z) (triTau * h) = triTau ^ 2 * pair u z h := by
  rw [pair, pair, ← mul_add, ← mul_sub, hr, hr]
  ring

private lemma proj_rotate {u : ℂ → ℂ} (hr : ∀ z, hf u (triTau * z) = triTau * hf u z)
    (h z : ℂ) : proj u h (triTau * z) = triTau ^ 4 * proj u h z := by
  have hh := pair_rotate hr z (-(triTau ^ 2 * h))
  rw [show triTau * -(triTau ^ 2 * h) = h by
      rw [mul_neg, ← mul_assoc, ← pow_succ', triTau_cube]; ring,
    show pair u z (-(triTau ^ 2 * h)) = pair u z (triTau ^ 2 * h) by
      rw [pair, pair, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]] at hh
  have hh' := pair_rotate hr z (triTau * h)
  rw [← mul_assoc, ← sq] at hh'
  unfold proj fourthProjection
  rw [hh,hh',pair_rotate hr]
  linear_combination -triTau ^ 2 * pair u z (triTau ^ 2 * h) * triTau_six

private lemma char_double_zero {F : ℂ → ℂ} (hd : Differentiable ℂ F)
    (h : ∀ z, F (triTau * z) = triTau ^ 4 * F z) : F 0 = 0 ∧ deriv F 0 = 0 := by
  constructor
  · by_contra hn
    have he := h 0
    rw [mul_zero] at he
    exact triTau_four_ne_one (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))
  · have he := (hd (triTau * 0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0 : ℂ)).const_mul triTau)
    change HasDerivAt (fun z => F (triTau * z)) _ _ at he
    rw [funext h, mul_zero, mul_one, mul_comm (deriv F 0)] at he
    by_contra hn
    exact triTau_four_ne_tau (mul_right_cancel₀ hn
      (he.unique ((hd 0).hasDerivAt.const_mul (triTau ^ 4))).symm)

private theorem centred_proj_zero {r : ℂ} {hr : ‖r‖ = 1} {u : ℂ → ℂ}
    (hz : (triRot r hr).SimpleZeros 0 u) (hu : IsLLL u)
    (hq : QuasiPeriodic (triRot r hr).ω u) (h z : ℂ) : proj u h z = 0 := by
  have hrot := centred_triangular_rotate hz hu hq
  have hr' := proj_rotate hrot h
  have hd := proj_entire hu h
  obtain ⟨h₀,h₁⟩ := char_double_zero hd hr'
  obtain ⟨d,he⟩ := pair_square hz hu hq hd h₀ h₁ (proj_period h)
  have hh : triTau ^ 4 * proj u h z = triTau ^ 2 * proj u h z := by
    rw [← hr', he, he, hrot]
    ring
  by_contra hn
  exact triTau_four_ne_sq (mul_right_cancel₀ hn hh)

/-- The identity holds at every centre even if the magnetic phases are
arbitrary and the vortex at the origin is translated elsewhere. -/
theorem triangular_fourthProjection {T : Torus} (u : State T) (hu : Triangular u) (z h : ℂ) :
    fourthProjection (relPair u z) h = 0 := by
  obtain ⟨r,hr,c,hz⟩ := hu
  have hq := hz.one_flux_quasiPeriodic (triRot_N r hr) u.admissible.1 u.admissible.2.1
  have hc := hz.magTrans u.admissible.1 (-c)
  rw [neg_add_cancel] at hc
  have he := centred_proj_zero hc (isLLL_magTrans _ u.admissible.1)
    (quasiPeriodic_magTrans hq (-c)) h (z - c)
  rw [proj_translate, sub_neg_eq_add, sub_add_cancel] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (gauge_ne _ _))

end
end Vortex
