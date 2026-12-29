import ExactCertificates.Interpolation
import ExactCertificates.Lift
import Vortex.CoreGap

/-!
# The Fourier correction from interpolation nodes to true shells

A single anti-invariant radial correction works for both residuals. In the
bilateral case its negative is added to the direct test function and its
positive is thereby added to the transformed test function.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open SQ MeasureTheory Vortex
open scoped Real FourierTransform

namespace Interpolation

private def character (ξ x : Plane) :=
  Complex.exp ((-2 * π * inner ℝ x ξ : ℝ) * Complex.I)

private theorem radialIntegral (P : RadialPair) (ξ : Plane) :
    (∫ x, character ξ x * P.f (‖x‖^2)) = (P.g (‖ξ‖^2) : ℂ) := by
  rw [← P.fourier, Real.fourier_eq']
  rfl

private theorem radialIntegrable (P : RadialPair) (ξ : Plane) :
    Integrable (fun x => character ξ x * (P.f (‖x‖^2) : ℂ)) := by
  have hf := integrable_of_quadDecay P.continuous_plane_f (quadDecay_radial P.decay_f)
  apply hf.norm.mono' ((show Continuous (character ξ) by unfold character; fun_prop).mul
    P.continuous_plane_f).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Pi.mul_apply, norm_mul, show ‖character ξ x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]

private lemma linDecay {f g : ℝ → ℝ} (a : ℝ)
    (hf : ∃ C, ∀ s, 0 ≤ s → |f s| ≤ C / (1+s)^2)
    (hg : ∃ C, ∀ s, 0 ≤ s → |g s| ≤ C / (1+s)^2) :
    ∃ C, ∀ s, 0 ≤ s → |f s + g s * a| ≤ C / (1+s)^2 := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D*|a|, fun s hs => (abs_add_le _ _).trans ?_⟩
  rw [abs_mul, add_div, mul_div_right_comm]
  exact add_le_add (hC _ hs) (mul_le_mul_of_nonneg_right (hD _ hs) (abs_nonneg _))

/-- Add a real scalar multiple of a radial Fourier pair to another pair. -/
def linPair (P Q : RadialPair) (a : ℝ) : RadialPair where
  f s := P.f s + Q.f s * a
  g s := P.g s + Q.g s * a
  cont_f := P.cont_f.add (Q.cont_f.mul continuous_const)
  cont_g := P.cont_g.add (Q.cont_g.mul continuous_const)
  decay_f := linDecay a P.decay_f Q.decay_f
  decay_g := linDecay a P.decay_g Q.decay_g
  fourier ξ := by
    rw [Real.fourier_eq']
    change (∫ x, character ξ x * ((P.f (‖x‖^2) + Q.f (‖x‖^2)*a : ℝ) : ℂ)) = _
    simp only [Complex.ofReal_add, Complex.ofReal_mul, mul_add, ← mul_assoc]
    rw [integral_add (radialIntegrable P ξ) ((radialIntegrable Q ξ).mul_const _),
      integral_mul_const, radialIntegral, radialIntegral]

theorem restore_vortex (F : ℝ → ℝ) (x : ℝ) :
    restore F x = Vortex.G ((17/50)*beta) x * F (beta*x) := by
  unfold restore Vortex.G
  rw [show Spectrum.beta = beta from rfl, Spectrum.h]
  congr 2
  ring

theorem restore_add (F H : ℝ → ℝ) (x : ℝ) :
    restore (F+H) x = restore F x + restore H x := by
  simp only [restore, Pi.add_apply, mul_add]

variable (I : FiniteInverse (-1))

include I in
/-- The same Fourier difference raises all extra nodes of every admissible profile. -/
theorem extra_correction :
    ∃ (P : RadialPair) (F : ℝ → ℝ),
      (∀ x, restore F x = P.f x - P.g x) ∧
      ∀ S : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → epsilon₀ * integerDist nodes t ^ 2 ≤ S t) →
        (∀ n ∈ nodes, S n = 0) →
        (∀ n ∈ shells, S n + F n = 0) ∧
        (∀ t : ℝ, 0 ≤ t → stableMargin * stabilityWeight t ≤
          Real.exp (-π * (17/50) * t) * (S t + F t)) := by
  obtain ⟨P,F,_,hP,hs,hj,hc⟩ := interpolate (by norm_num : |(-1:ℝ)| = 1) I
    extraValue (fun _ => 0) extraJet_sum.1
  refine ⟨P,F,fun x => by rw [hP]; ring,fun S hS hz =>
    lift_to_shells hS hz (hs 2) hj ?_⟩
  intro t ht
  have h := hc t ht
  change |iteratedDeriv 2 F t| / 2 ≤ 40145*1380000*(∑' k, extraJet k) at h
  linarith only [h,abs_nonneg (iteratedDeriv 2 F t)]

/-- The original bound in normalized coordinates, including the origin. -/
structure AtNodes (F : ℝ → ℝ) : Prop where
  lower : ∀ t : ℝ, 0 ≤ t → epsilon₀ * integerDist nodes t ^ 2 ≤ F t
  zero : ∀ n ∈ nodes, F n = 0

/-- The true-shell lower bound in physical coordinates. -/
structure AtShells (P : ℝ → ℝ) (c : ℝ) : Prop where
  lower : ∀ x : ℝ, 0 ≤ x → c * stabilityWeight (beta*x) ≤ P x
  zero : ∀ x : ℝ, 0 < x → (∃ n ∈ shells, beta*x = (n:ℝ)) → P x = 0

theorem AtNodes.lower_restored {S : ℝ → ℝ} (hS : AtNodes S) {x : ℝ} (hx : 0 < x) :
    epsilon₀ * nodeWeight x ≤ restore S x := by
  rw [restore_vortex, nodeWeight, ite_eq_right hx.ne', mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hS.lower _ (mul_pos beta_pos hx).le) (G_pos _ _).le

theorem AtNodes.zero_restored {S : ℝ → ℝ} (hS : AtNodes S) (x : ℝ)
    (h : ∃ n ∈ shells, beta*x = (n:ℝ)) : restore S x = 0 := by
  obtain ⟨n,hn,he⟩ := h
  rw [restore_vortex, he, hS.zero n (shells_subset_nodes hn), mul_zero]

include I in
theorem shell_correction :
    ∃ Q : RadialPair, ∀ S : ℝ → ℝ, AtNodes S →
      AtShells (fun x => restore S x + (Q.f x - Q.g x)) stableMargin := by
  obtain ⟨Q,F,hQ,h⟩ := extra_correction I
  refine ⟨Q,fun S hS => ?_⟩
  obtain ⟨hz,hl⟩ := h S hS.lower hS.zero
  constructor
  · intro x hx
    rw [← hQ, ← restore_add, restore, Pi.add_apply, show Spectrum.beta = beta from rfl,
      Spectrum.h, ← neg_mul]
    exact hl _ (mul_nonneg beta_pos.le hx)
  · rintro x _ ⟨n,hn,he⟩
    rw [← hQ, ← restore_add, restore_vortex, Pi.add_apply, he, hz _ hn, mul_zero]

include I in
/-- Lift the Laguerre-corrected one-sided certificate in (A). -/
theorem lift_single (P : ℝ → ℝ) (ℓ : ℝ) (R : RadialPair) (S : ℝ → ℝ)
    (hS : AtNodes S) (he : ∀ x, corrected P ℓ R x = restore S x) :
    ∃ R' : RadialPair, AtShells (corrected P ℓ R') stableMargin := by
  obtain ⟨Q,hQ⟩ := shell_correction I
  have h : corrected P ℓ (linPair R Q 1) = fun x => restore S x + (Q.f x - Q.g x) := by
    funext x
    rw [← he]
    simp only [corrected, linPair]
    ring
  exact ⟨linPair R Q 1, h.symm ▸ hQ S hS⟩

include I in
/-- Both energy inequalities follow from the original one-sided certificate. -/
theorem gap_single {T : Torus} (u : State T) (P : ℝ → ℝ) (ℓ : ℝ)
    (R : RadialPair) (S : ℝ → ℝ) (hS : AtNodes S)
    (he : ∀ x, corrected P ℓ R x = restore S x)
    (hp : ∀ {T : Torus} (v : State T), Summable (fun k => P (T.sk k) * q v k)) (hℓ : 0 ≤ ℓ) :
    epsilon₀ * nodeGap u ≤ deficit u P ∧ stableMargin * shellGap u ≤ deficit u P := by
  obtain ⟨R',h⟩ := lift_single I P ℓ R S hS he
  constructor
  · refine gap_from_correction u P ℓ R hp ?_ hℓ nodeWeight epsilon₀ nodeWeight_zero
      (summable_nodeWeight T) ?_
    · intro x _ hx
      rw [he]
      exact hS.zero_restored _ hx
    · intro x hx
      rw [he]
      exact hS.lower_restored hx
  · refine gap_from_correction u P ℓ R' hp h.zero hℓ shellWeight stableMargin shellWeight_zero
      (summable_shellWeight T) ?_
    intro x hx
    rw [shellWeight, ite_eq_right hx.ne']
    exact h.lower x hx.le

private theorem scale_shells {P Q : ℝ → ℝ} {a A : ℝ} (ha : 0 < a) (hA : a ≤ A)
    (hP : AtShells P stableMargin) (he : ∀ x, a * Q x = P x) :
    AtShells Q (stableMargin/A) := by
  constructor
  · intro x hx
    have hn : 0 ≤ stabilityWeight (beta*x) := by
      rw [stabilityWeight_eq]
      have ht := mul_nonneg beta_pos.le hx
      positivity
    have hp := hP.lower x hx
    rw [← he] at hp
    rw [div_mul_eq_mul_div, div_le_iff₀ (ha.trans_le hA), mul_comm (Q x)]
    have hq : 0 ≤ Q x := nonneg_of_mul_nonneg_right
      ((mul_nonneg (by norm_num [stableMargin]) hn).trans hp) ha
    exact hp.trans (mul_le_mul_of_nonneg_right hA hq)
  · intro x hx h
    exact (mul_eq_zero.mp ((he x).trans (hP.zero x hx h))).resolve_left ha.ne'

include I in
/-- Lift both sides of certificate (B) with the very same correction, including x = 0. -/
theorem lift_bilateral (g : ℝ → ℝ) (R : RadialPair) (S₁ S₂ : ℝ → ℝ)
    (h₁ : AtNodes S₁) (h₂ : AtNodes S₂) {a A : ℝ} (ha : 0 < a) (hA : a ≤ A)
    (he₁ : ∀ x, a * (g x - R.f x) = restore S₁ x)
    (he₂ : ∀ x, a * R.g x = restore S₂ x) :
    ∃ R' : RadialPair, AtShells (fun x => g x - R'.f x) (stableMargin/A) ∧
      AtShells R'.g (stableMargin/A) := by
  obtain ⟨Q,hQ⟩ := shell_correction I
  let R' := linPair R (linPair Q.swap Q (-1)) a⁻¹
  refine ⟨R', scale_shells ha hA (hQ _ h₁) ?_, scale_shells ha hA (hQ _ h₂) ?_⟩
  · intro x
    rw [← he₁]
    simp only [R',linPair,RadialPair.swap]
    field_simp
    ring
  · intro x
    rw [← he₂]
    simp only [R',linPair,RadialPair.swap]
    field_simp
    ring

end Interpolation
end
end TriangularVortexLattices.ExactCertificates
