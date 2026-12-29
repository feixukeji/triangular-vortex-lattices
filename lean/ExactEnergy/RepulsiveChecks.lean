import ExactEnergy.RepulsiveRemote

/-!
# Finite inequalities sufficient for the scalar and bilateral certificates

All profiles below use the true finite matrix. The intervals in the tests
are compact. The only coefficient norms are finite sums over its columns.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

open SQ.Torus

variable {σ s r ℓ d : ℝ} {g Y : ℝ → ℝ} {T : Torus}

def finiteBracket (I : FiniteInverse σ) (g : ℝ → ℝ) (b : Free) :=
  Bracket.ofCoefficients b (finiteSolution I g b)

/-- A scalar signed solution has no periodic pole at zero. -/
structure ScalarTest (I : FiniteInverse (-1)) (g : ℝ → ℝ) (b : Free) : Prop where
  size : SizeBounds b (finiteSolution I g b)
  bracket : (finiteBracket I g b).Positive
  compact : CompactBound (residual I g (b.wave (-1)))

def ScalarChecks (I : FiniteInverse (-1)) (Y : ℝ → ℝ) (ℓ : ℝ) :=
  ∃ a c d, ScalarTest I (Far.singleTarget Y ℓ) (scalarFree a c d)

variable {Im : FiniteInverse (-1)} {Ip : FiniteInverse 1}

theorem ScalarTest.margin {b : Free} (h : ScalarTest Im g b)
    (hg : AtPositiveNodes g) (hr : Far.ControlledTarget g) :
    ∃ X, Signed (-1) X ∧ Margin (g+X) := by
  have hσ : |(-1:ℝ)| = 1 := by norm_num
  exact scalar_margin hσ Im hg (fun _ ht => (hr _ ht).smooth) (b.signed _)
    (residual_budget hσ Im b hr h.size.mass)
    ⟨h.compact,h.bracket.far (signed_curvature_far hσ Im b hr h.size)⟩

theorem target_nodes (a d : ℝ) (hy : AtPositiveNodes Y) :
    AtPositiveNodes (target d a Y) := by
  intro n hn
  exact (show ContDiffAt ℝ 2 (fun t => a * Real.exp (-sigma d*t)) n by fun_prop).mul (hy n hn)

theorem one_le_node {n : ℤ} (hn : n ∈ nodes) : (1:ℝ) ≤ n := by
  exact_mod_cast (show 1 ≤ n from hn.1)

theorem scalar_nodes (hy : AtPositiveNodes Y) (ℓ : ℝ) : AtPositiveNodes (Far.singleTarget Y ℓ) :=
  target_nodes _ _ (fun n hn => (hy n hn).sub
    (contDiffAt_const.mul (Far.lag_jet (one_le_node hn)).smooth))

theorem ScalarChecks.gaps (h : ScalarChecks Im Y ℓ) (hy : AtPositiveNodes Y)
    (hr : Far.ControlledTarget (Far.singleTarget Y ℓ)) (hℓ : 0 ≤ ℓ)
    (hp : ∀ {S : Torus} (u : State S), Summable (fun k => profile Y (sk S k)*q u k))
    (u : State T) :
    epsilon₀ * nodeGap u ≤ deficit u (profile Y) ∧
    stableMargin * shellGap u ≤ deficit u (profile Y) := by
  obtain ⟨a,c,d,hb⟩ := h
  obtain ⟨X,hx,hg⟩ := hb.margin (scalar_nodes hy ℓ) hr
  obtain ⟨R,_,hR⟩ := hx.pair
  refine gap_single Im u (profile Y) ℓ R _ hg.atNodes ?_ hp hℓ
  intro x
  rw [restore_add,Far.singleTarget_restore,hR,corrected]
  ring

structure SingleChecks (Im : FiniteInverse (-1)) : Prop where
  U_test : ∀ s, 0 < s → s < 1 → ScalarChecks Im (U s) 0
  W_test : ∀ s, 0 < s → s < 1 → ∃ ℓ, 0 ≤ ℓ ∧ ℓ ≤ 1 ∧ ScalarChecks Im (W s) ℓ

theorem SingleChecks.U_gaps (h : SingleChecks Im) (u : State T) (hs : 0 < s) (hs' : s < 1) :
    epsilon₀ * nodeGap u ≤ deficit u (profile (U s)) ∧
    stableMargin * shellGap u ≤ deficit u (profile (U s)) :=
  (h.U_test s hs hs').gaps (fun _ hn => (Far.rational_jets hs.le hs'.le (one_le_node hn)).1.smooth)
    (Far.single_profiles hs.le hs'.le le_rfl zero_le_one).1 le_rfl
    (fun v => summable_profile_U v hs hs'.le) u

theorem SingleChecks.W_gaps (h : SingleChecks Im) (u : State T) (hs : 0 < s) (hs' : s < 1) :
    epsilon₀ * nodeGap u ≤ deficit u (profile (W s)) ∧
    stableMargin * shellGap u ≤ deficit u (profile (W s)) := by
  obtain ⟨ℓ,h₀,h₁,hw⟩ := h.W_test s hs hs'
  exact hw.gaps (fun _ hn => (Far.rational_jets hs.le hs'.le (one_le_node hn)).2.1.smooth)
    (Far.single_profiles hs.le hs'.le h₀ h₁).2 h₀
    (fun v => summable_profile_W v hs hs') u

structure BilateralTest (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
    (g : ℝ → ℝ) (m p : Free) : Prop where
  minus : SizeBounds m (finiteSolution Im g m)
  plus : SizeBounds p (finiteSolution Ip g p)
  bracket : ∀ σ : ℝ, |σ| = 1 →
    (Bracket.half σ (finiteBracket Im g m) (finiteBracket Ip g p)).Positive
  compact : ∀ σ : ℝ, |σ| = 1 →
    CompactBound (half σ (residual Im g (m.wave (-1))) (residual Ip g (p.wave 1)))

def BilateralChecks (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1) (g : ℝ → ℝ) (r : ℝ) :=
  BilateralTest Im Ip g (repulsiveFree (-1) r) (repulsiveFree 1 r)

theorem BilateralTest.bounds {m p : Free} (h : BilateralTest Im Ip g m p)
    (hr : Far.ControlledTarget g) :
    JointBounds (residual Im g (m.wave (-1))) (residual Ip g (p.wave 1)) := by
  have hm : |(-1:ℝ)| = 1 := by norm_num
  have hp : |(1:ℝ)| = 1 := by norm_num
  have h₁ := signed_curvature_far hm Im m hr h.minus
  have h₂ := signed_curvature_far hp Ip p hr h.plus
  exact ⟨residual_budget hm Im m hr h.minus.mass,residual_budget hp Ip p hr h.plus.mass,
    ⟨h.compact 1 hp,Bracket.Positive.far_half hp (h.bracket 1 hp) h₁ h₂⟩,
    ⟨h.compact (-1) hm,Bracket.Positive.far_half hm (h.bracket (-1) hm) h₁ h₂⟩⟩

theorem BilateralChecks.margin (h : BilateralChecks Im Ip g r) (hg : AtPositiveNodes g)
    (hr : Far.ControlledTarget g) :
    ∃ X Y, Paired X Y ∧ Margin (fun t => g t + X t) ∧ Margin Y :=
  bilateral_margin Im Ip hg (fun _ ht => (hr _ ht).smooth)
    ((repulsiveFree _ r).signed _) ((repulsiveFree _ r).signed _) (BilateralTest.bounds h hr)

end Vortex.Repulsive
end
