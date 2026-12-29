import ExactIntegration.PhysicalEnergy
import ExactEnergy.Critical
import ExactEnergy.RepulsiveCases
import ExactIntegration.Tables

/-!
# Consequences of the crossing and the sharp thresholds

This file is independent of the compact Fourier sign computations. The
comparisons quantify over physical states of arbitrary phases. In
particular, above the crossing no triangular state can minimize the
energy, even when competitors come from a different torus.
-/

open SQ SQ.Torus TriangularVortexLattices.ExactEnergy
open scoped Real

namespace Vortex.Paper
noncomputable section

variable {T : Torus} {a b α : ℝ} {K : ℕ}

/-- The two crossing energies and the relative bound in Theorem 1(ii). -/
theorem square_comparison (ha : 0 ≤ a) (s : State squareTorus) (u : State T)
    (hu : Triangular u) :
    0 < b₁ a ∧ 0 < b₂ a ∧ 0 < 1 - b₁ a / b₂ a ∧ 1 - b₁ a / b₂ a < 0.0165 ∧
    (∀ x, energy a x s = energy a x u ↔ x = b₂ a) ∧
    (∀ x, energy a x s < energy a x u ↔ b₂ a < x) ∧
    (∀ x, energy a x u < energy a x s ↔ x < b₂ a) := by
  obtain ⟨t⟩ := state_nonempty triTorus
  have h (x : ℝ) : energy a x t = energy a x u :=
    (triangular_energy a x t (triangular_on_triTorus t)).trans (triangular_energy a x u hu).symm
  refine ⟨b₁_pos ha,b₂_pos ha,(square_relative_error ha).1,(square_relative_error ha).2,?_,?_,?_⟩
  · intro x
    rw [← h x]
    exact (square_crossing s t ha x).1
  · intro x
    rw [← h x]
    exact (square_crossing s t ha x).2.1
  · intro x
    rw [← h x]
    exact (square_crossing s t ha x).2.2

theorem above_crossing (ha : 0 ≤ a) (hb : b₂ a < b) (u : State T) (hu : Triangular u) :
    ¬ IsLeast (allEnergies a b) (energy a b u) := by
  obtain ⟨s⟩ := state_nonempty squareTorus
  have h := ((square_comparison ha s u hu).2.2.2.2.2.1 b).mpr hb
  exact fun hm => h.not_ge (hm.2 ⟨squareTorus,s,rfl⟩)

/-- Theorem 1(iii), distinguishing strict subcritical positivity,
critical nonattainment, and arbitrary negative energies above the threshold. -/
theorem collapse (ha : 0 ≤ a) :
    0 < collapseThreshold a ∧ collapseThreshold 0 = 2 * √2 ∧
    (∀ x, BddBelow (allEnergies a x) ↔ x ≤ collapseThreshold a) ∧
    IsGLB (allEnergies a (collapseThreshold a)) 0 ∧
    0 ∉ allEnergies a (collapseThreshold a) ∧
    (∀ x, collapseThreshold a < x → ∀ c : ℝ, ∃ S : Torus, ∃ u : State S, energy a x u < c) := by
  obtain ⟨_,hp,he,hi,_,hn,hz⟩ := collapse_theorem ha
  refine ⟨hp,hz,he,hi,hn,?_⟩
  intro x hx c
  obtain ⟨_,⟨S,u,rfl⟩,h⟩ := not_bddBelow_iff.mp (not_boundedBelow_of_gt_collapse ha hx) c
  exact ⟨S,u,h⟩

/-- Both thresholds in Theorem 2 with uniqueness attached to the
particular numbers enclosed by the certified intervals. -/
theorem thickness_crossings :
    (∀ x : ℝ, 0 < x → (b₁ x = 3 * √π / 2 * x ↔ x = criticalThickness) ∧
      (b₂ x = 3 * √π / 2 * x ↔ x = criticalThickness₂)) ∧
    criticalThickness < criticalThickness₂ ∧
    (1.06261551 < criticalThickness ∧ criticalThickness < 1.06261558 ∧
      0.59951660 < criticalThickness / √π ∧ criticalThickness / √π < 0.59951664) ∧
    (1.08444386 < criticalThickness₂ ∧ criticalThickness₂ < 1.08444393 ∧
      0.61183193 < criticalThickness₂ / √π ∧ criticalThickness₂ / √π < 0.61183197) := by
  refine ⟨?_,criticalThickness_lt_second,criticalThickness_enclosure,criticalThickness₂_enclosure⟩
  intro x hx
  exact ⟨⟨fun he => existsUnique_thickness.unique ⟨hx,he⟩
      ⟨criticalThickness_pos,b₁_criticalThickness⟩,fun h => h.symm ▸ b₁_criticalThickness⟩,
    ⟨fun he => existsUnique_second_thickness.unique ⟨hx,he⟩
      ⟨criticalThickness₂_pos,b₂_criticalThickness₂⟩,fun h => h.symm ▸ b₂_criticalThickness₂⟩⟩

/-- The two physical comparisons for positive dipole strength.
At the collapse boundary the energy has infimum zero and no optimizer. -/
theorem physical_crossings (P : PhysicalParameters) (hd : 0 < P.d)
    (s : State squareTorus) (t : State triTorus) :
    (P.projectedEnergy s < P.projectedEnergy t ↔ P.aS/P.d < scatteringBoundary P.a (b₂ P.a)) ∧
    (P.projectedEnergy s = P.projectedEnergy t ↔ P.aS/P.d = scatteringBoundary P.a (b₂ P.a)) ∧
    (BddBelow P.energySet ↔ scatteringBoundary P.a (collapseThreshold P.a) ≤ P.aS/P.d) ∧
    (P.aS/P.d = scatteringBoundary P.a (collapseThreshold P.a) →
      IsGLB P.energySet 0 ∧ 0 ∉ P.energySet) ∧
    (P.aS = 0 → (P.projectedEnergy s < P.projectedEnergy t ↔ criticalThickness₂ < P.a)) :=
  ⟨(P.square_crossing hd s t).1,(P.square_crossing hd s t).2,P.scattering_boundedBelow_iff hd,
    P.scattering_endpoint hd,fun hs => P.square_zero_scattering hd hs s t⟩

/-- Theorem 4, failure above the upper contact endpoint. -/
theorem repulsive_sharp (hK : 1 < K) (hn : EisensteinNorm K) (ha : 0 ≤ a) (hα : 1 < α) :
    ∃ S : Torus, ∃ X : Fin K → State S, multiEnergy a 0 α X < interEnergy K a 0 α := by
  have h := hn.small hK
  exact repulsive_contact_counterexample (by omega) ha hα

/-- Theorem 5, including both sides of the attractive contact endpoint. -/
theorem attractive_critical (hK : 1 < K) (ha : 0 ≤ a) :
    (BddBelow (allMultiEnergies K a b (criticalAlpha K)) ↔ b ≤ √π * a) ∧
    (b ≤ √π * a → IsLeast (allMultiEnergies K a b (criticalAlpha K)) 0 ∧
      ∀ S : Torus, ∀ X : Fin K → State S,
        multiEnergy a b (criticalAlpha K) X = 0 ↔ Coincident X) ∧
    (√π * a < b → ∀ c : ℝ, ∃ S : Torus, ∃ X : Fin K → State S,
      multiEnergy a b (criticalAlpha K) X < c) ∧
    (∀ x, x < criticalAlpha K → ¬ BddBelow (allMultiEnergies K a 0 x)) := by
  obtain ⟨he,hm⟩ := attractive_endpoint (b := b) hK ha
  refine ⟨he,hm,?_,fun _ hx => not_boundedBelow_contact_of_lt_critical hK ha hx⟩
  intro hb c
  obtain ⟨_,⟨S,X,rfl⟩,h⟩ := not_bddBelow_iff.mp (mt he.mp hb.not_ge) c
  exact ⟨S,X,h⟩

end
end Vortex.Paper
