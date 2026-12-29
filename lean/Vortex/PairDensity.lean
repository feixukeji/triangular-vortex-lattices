import Vortex.SeriesUnique
import ExactFourier.PairGenerating

/-!
# Identification of relative angular momentum

Compare the two absolutely convergent expansions on the common interval
(0,1/3). The cell integral therefore computes every Fourier coefficient Bⱼ.
-/
open SQ SQ.Torus
open scoped Real
noncomputable section
namespace Vortex

variable {T : Torus}

theorem B_eq_relativeMass (u : State T) : B u = relativeMass u :=
  B_eq_of_power_series u (relativeMass u) (fun _ ht ht' => hasSum_relativeMass u ht ht')

theorem B_nonneg (u : State T) (j : ℕ) : 0 ≤ B u j := by
  rw [B_eq_relativeMass]
  exact relativeMass_nonneg u j

theorem B_odd (u : State T) {j : ℕ} (hj : Odd j) : B u j = 0 := by
  rw [B_eq_relativeMass]
  exact relativeMass_odd u hj

/-- The normalization of equation (pairdensity) in the paper. -/
theorem pairdensity (u : State T) (j : ℕ) :
    (4:ℝ)⁻¹ ^ j * cellAvg T.ω (relativeWeight u j) =
      (π/2)^j / j.factorial * B u j := by
  rw [B_eq_relativeMass, relativeMass, ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), ← mul_pow]
  have h : (π/2) * (1/(2*π)) = (4:ℝ)⁻¹ := by have hp := Real.pi_pos; field_simp; ring
  rw [h]

/-- After identification, the radius of convergence extends to all positive t < 1. -/
theorem laguerre_spectrum (u : State T) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    HasSum (fun j => B u j * t^j) ((1-t)⁻¹ * spectrum u (G ((1+t)/(1-t)))) := by
  rw [B_eq_relativeMass]
  exact hasSum_relativeMass u ht ht'

theorem B_zero (u : State T) : B u 0 = spectrum u (G 1) := by
  simp [B,lagWeight,laguerre,spectrum]

end Vortex
