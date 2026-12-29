import SQ.A.Duality
import Vortex.Model

noncomputable section
open SQ SQ.Torus MeasureTheory
open scoped Real ComplexConjugate InnerProductSpace FourierTransform
namespace Vortex

variable {T : Torus}

/-- Proposition 2.1 for real radial Fourier pairs. The two sides are
absolutely convergent, including the shifted reciprocal lattice. -/
theorem pairing (u v : State T) :
    ∃ (κ : ℂ) (hκ : ∀ m, v.phase.χ m = u.phase.χ m *
          Complex.exp (2 * π * Complex.I * (crs (T.lat m) κ : ℂ))),
    ∀ R : RadialPair,
      Summable (fun k : Label => (R.f (sk T k) : ℂ) * PA u.u v.u k) ∧
      Summable (fun k : Label => R.g (‖κ + T.ak k‖ ^ 2) * ‖A12 κ hκ u.u v.u k‖ ^ 2) ∧
      (∑' k : Label, (R.f (sk T k) : ℂ) * PA u.u v.u k) =
        ((∑' k : Label, R.g (‖κ + T.ak k‖ ^ 2) * ‖A12 κ hκ u.u v.u k‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨κ,hκ⟩ := exists_kappa u.phase v.phase
  exact ⟨κ,hκ,fun R => identity_P κ hκ R u.u v.u⟩

theorem diagonal_pairing (u : State T) (R : RadialPair) :
    spectrum u R.f = spectrum u R.g := by
  have hκ : ∀ m, u.phase.χ m = u.phase.χ m *
      Complex.exp (2 * π * Complex.I * (crs (T.lat m) 0 : ℂ)) := by simp [crs]
  have h := (identity_P 0 hκ R u.u u.u).2.2
  have he (k : Label) : A12 0 hκ u.u u.u k = A u.u k := by
    rw [A12, A_def]
    apply congrArg (fun z : Sp u.phase => ⟪u.u, z⟫_ℂ)
    apply Subtype.ext
    change magTrans (0 + T.ak k) u.u.fn = magTrans (T.ak k) u.u.fn
    rw [zero_add]
  have hp (k : Label) : PA u.u u.u k = (q u k : ℂ) := by
    rw [PA, Complex.mul_conj', q]
    push_cast
    rfl
  apply Complex.ofReal_injective
  unfold spectrum
  rw [Complex.ofReal_tsum]
  simp only [hp, he, zero_add] at h
  simp only [Complex.ofReal_mul]
  exact h

end Vortex
