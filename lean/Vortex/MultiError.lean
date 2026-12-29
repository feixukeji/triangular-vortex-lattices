import Vortex.MultiGap

/-!
# From the two pointwise estimates to the spectral error

The punctured integral and the excess atom at the origin contribute
separately. Conversely, the spectral conditions alone make both
punctured integrals vanish for any pair with the required shell zeros.
-/
noncomputable section
open SQ SQ.Torus MeasureTheory Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open scoped Real Classical ENNReal
namespace Vortex

variable {T : Torus} {K : ℕ}

lemma offOrigin_lower {f : ℝ → ℝ} {μ : Measure ℂ} {c : ℝ}
    (h : Integrable (radialTest f) μ)
    (hs : Integrable (radialTest shellWeight) μ)
    (hl : ∀ x, 0 < x → c * stabilityWeight (beta * x) ≤ f x) :
    c * (∫ z, radialTest shellWeight z ∂μ) ≤ offOrigin f μ := by
  rw [split_origin hs, shellWeight_zero, mul_zero, zero_add, offOrigin, offOrigin,
    ← integral_const_mul]
  apply integral_mono_ae (hs.integrableOn.const_mul c) h.integrableOn
  filter_upwards [ae_restrict_mem (measurableSet_singleton (0:ℂ)).compl] with z hz
  have hx := pow_pos (norm_pos_iff.mpr (show z ≠ 0 from hz)) 2
  simpa only [radialTest,shellWeight,ite_eq_right hx.ne'] using hl _ hx

lemma offOrigin_vanish {f : ℝ → ℝ} {μ : Measure ℂ}
    (hs : Integrable (radialTest shellWeight) μ)
    (he : (∫ z, radialTest shellWeight z ∂μ) = 0)
    (hz : ∀ x : ℝ, 0 < x → (∃ n ∈ shells, beta*x = (n:ℝ)) → f x = 0) :
    offOrigin f μ = 0 := by
  have h := (integral_eq_zero_iff_of_nonneg shell_radial_nonneg hs).mp he
  have ha : radialTest f =ᵐ[μ.restrict ({0} : Set ℂ)ᶜ] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem (measurableSet_singleton (0:ℂ)).compl,
      ae_restrict_of_ae h] with z h₀ hv
    have hx := pow_pos (norm_pos_iff.mpr (show z ≠ 0 from h₀)) 2
    exact hz _ hx ((shellWeight_eq_zero hx).mp hv)
  rw [offOrigin,integral_congr_ae ha,integral_zero]

theorem bilateral_lower (U : Fin K → State T) (hK : 0 < K) (g : ℝ → ℝ) (R : RadialPair)
    (hi : Integrable (radialTest g) (directMeasure U K))
    (hz : ∀ x : ℝ, 0 < x → (∃ n ∈ shells, beta*x = (n:ℝ)) →
        g x - R.f x = 0 ∧ R.g x = 0)
    {c : ℝ}
    (hl : ∀ x : ℝ, 0 ≤ x → c * stabilityWeight (beta*x) ≤ g x - R.f x ∧
      c * stabilityWeight (beta*x) ≤ R.g x) :
    c * multiGap U ≤ (∫ z, radialTest g z ∂directMeasure U K) - theta triTorus g := by
  obtain ⟨hf,hg,_⟩ := measures_pairing U (by positivity : (0:ℝ) < K) R
  obtain ⟨h₁,h₂⟩ := shell_integrals U hK
  have h₀ := (hl 0 le_rfl).2
  rw [mul_zero] at h₀
  rw [bilateral U hK g R hi hz,multiGap,mul_add,mul_add,← mul_assoc c (stabilityWeight 0)]
  exact add_le_add (add_le_add
    (offOrigin_lower (f := fun x => g x - R.f x) (hi.sub hf) h₁ (fun x hx => (hl x hx.le).1))
    (offOrigin_lower hg h₂ (fun x hx => (hl x hx.le).2)))
    (mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr (overlapMass_ge_one U hK)))

theorem bilateral_zero (U : Fin K → State T) (hK : 0 < K) (g : ℝ → ℝ) (R : RadialPair)
    (hi : Integrable (radialTest g) (directMeasure U K))
    (hz : ∀ x : ℝ, 0 < x → (∃ n ∈ shells, beta*x = (n:ℝ)) →
        g x - R.f x = 0 ∧ R.g x = 0)
    (hu : multiGap U = 0) :
    (∫ z, radialTest g z ∂directMeasure U K) - theta triTorus g = 0 := by
  obtain ⟨h₁,h₂⟩ := shell_integrals U hK
  obtain ⟨ho,hd,hm⟩ := (multiGap_eq_zero U hK).mp hu
  rw [bilateral U hK g R hi hz,
    offOrigin_vanish h₁ ((direct_shell_iff U hK).mpr hd) (fun x a b => (hz x a b).1),
    offOrigin_vanish h₂ ((dual_shell_iff U hK).mpr hm) (fun x a b => (hz x a b).2),
    (overlapMass_eq_one U hK).mpr ho]
  ring

end Vortex
