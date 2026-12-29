import Vortex.GapRigidity
import Vortex.Decomposition
import ExactFourier.Vanishing

/-!
# The spectral identity in (coregap)

The pairing removes a genuine radial Fourier difference. The angular
projection accounts for the Laguerre contribution. Only the origin is
removed from the infinite sum, and its value is computed by applying the
same identity to a state on the one-flux triangular torus.
-/

noncomputable section
open SQ SQ.Torus MeasureTheory Set Filter TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open scoped Real Topology
namespace Vortex

variable {T : Torus}

def corrected (P : ℝ → ℝ) (ℓ : ℝ) (R : RadialPair) (x : ℝ) :=
  P x - ℓ * lagWeight 10 x + R.f x - R.g x

theorem corrected_series (u : State T) (P : ℝ → ℝ) (ℓ : ℝ) (R : RadialPair)
    (hp : Summable (fun k => P (sk T k) * q u k)) :
    HasSum (fun k => corrected P ℓ R (sk T k) * q u k)
      (spectrum u P - ℓ * B u 10) := by
  have hf : HasSum (fun k => R.f (sk T k) * q u k) (spectrum u R.f) :=
    (summable_mul_q u (summable_radial_ak R.decay_f)).hasSum
  have hg : HasSum (fun k => R.g (sk T k) * q u k) (spectrum u R.g) :=
    (summable_mul_q u (summable_radial_ak R.decay_g)).hasSum
  have h := ((hp.hasSum.sub ((summable_lagWeight u 10).hasSum.mul_left ℓ)).add hf).sub hg
  rw [diagonal_pairing u R, add_sub_cancel_right] at h
  exact h.congr_fun (fun k => by unfold corrected; ring)

theorem corrected_origin (P : ℝ → ℝ) (ℓ : ℝ) (R : RadialPair)
    (hp : ∀ v : State triTorus, Summable (fun k => P (sk triTorus k) * q v k))
    (hz : ∀ x : ℝ, 0 < x → (∃ n ∈ shells, beta*x = (n:ℝ)) → corrected P ℓ R x = 0) :
    corrected P ℓ R 0 = theta triTorus P := by
  obtain ⟨v⟩ := state_nonempty triTorus
  have hv := triangular_on_triTorus v
  have he := (corrected_series v P ℓ R (hp v)).tsum_eq
  have h₁ : B v 10 = 0 := B_triangular v hv 1
  rw [h₁, mul_zero, sub_zero, triangular_spectrum v hv, tsum_eq_single 0] at he
  · simpa using he
  · intro k hk
    have hq : 0 < q v k := by rw [q_one_flux v triTorus_N]; exact one_pos
    rw [hz _ (sk_pos triTorus hk) (hv.support_shells hk hq), zero_mul]

/-- Equation (coregap), including convergence of its series off the origin. -/
theorem coregap (u : State T) (P : ℝ → ℝ) (ℓ : ℝ) (R : RadialPair)
    (hp : ∀ {T : Torus} (v : State T), Summable (fun k => P (sk T k) * q v k))
    (hz : ∀ x : ℝ, 0 < x → (∃ n ∈ shells, beta*x = (n:ℝ)) → corrected P ℓ R x = 0) :
    HasSum (fun k => if k = 0 then 0 else corrected P ℓ R (sk T k) * q u k)
      (deficit u P - ℓ * B u 10) := by
  have h := corrected_series u P ℓ R (hp u)
  have h₀ := hasSum_ite_eq (α := ℝ) (β := Label) (0 : Label) (corrected P ℓ R 0)
  have ha := h.sub h₀
  rw [corrected_origin P ℓ R (fun v => hp v) hz, sub_right_comm] at ha
  refine ha.congr_fun fun k => ?_
  by_cases hk : k = 0 <;> simp [hk, corrected_origin P ℓ R (fun v => hp v) hz]

theorem gap_from_correction (u : State T) (P : ℝ → ℝ) (ℓ : ℝ) (R : RadialPair)
    (hp : ∀ {T : Torus} (v : State T), Summable (fun k => P (sk T k) * q v k))
    (hz : ∀ x : ℝ, 0 < x → (∃ n ∈ shells, beta*x = (n:ℝ)) → corrected P ℓ R x = 0)
    (hℓ : 0 ≤ ℓ) (weight : ℝ → ℝ) (c : ℝ) (h₀ : weight 0 = 0)
    (hs : Summable (fun k => weight (sk T k)))
    (hl : ∀ x : ℝ, 0 < x → c * weight x ≤ corrected P ℓ R x) :
    c * spectrum u weight ≤ deficit u P := by
  have h := coregap u P ℓ R hp hz
  have hd := (summable_mul_q u hs).hasSum.mul_left c
  refine le_trans (b := deficit u P - ℓ * B u 10) ?_
    (sub_le_self _ (mul_nonneg hℓ (B_nonneg u _)))
  rw [← h.tsum_eq, spectrum, ← tsum_mul_left]
  apply hd.summable.tsum_le_tsum _ h.summable
  intro k
  by_cases hk : k = 0
  · simp [hk,h₀]
  rw [if_neg hk, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hl _ (sk_pos T hk)) (q_bounds u k).1

end Vortex
