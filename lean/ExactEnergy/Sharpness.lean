import ExactEnergy.LargeCell
import Vortex.Residual

/-!
# Sharpness of the collapse bound

The energy of one and the same sequence of unit states is asymptotic
to the plane value with a remainder tending to zero in absolute energy.
The sequence gives sharpness even where its leading term vanishes.
-/

open SQ SQ.Torus Set Filter Topology TriangularVortexLattices.ExactEnergy
open scoped Real
noncomputable section
namespace Vortex

variable {S : Torus}

/-- The large-cell asymptotic with absolute error tending to zero. -/
theorem trialSequence_asymptotic (hS : S.N = 1) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Tendsto (fun n : ℕ => energy a b (trialSequence hS n).2 -
      (n : ℝ)^2 / 2 * (1 - b / collapseThreshold a)) atTop (𝓝 0) := by
  have he := trialSequence_error hS ha b
  have hg := scaledG_residual S hS (by norm_num : (0:ℝ) < 2)
  have hf := scaledFG_residual S hS ha
  have h := he.add (hg.sub (hf.const_mul b))
  rw [mul_zero, sub_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [collapseThreshold, div_inv_eq_mul]
  ring

theorem trialSequence_at_collapse (hS : S.N = 1) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => energy a (collapseThreshold a) (trialSequence hS n).2) atTop (𝓝 0) := by
  simpa only [div_self (collapseThreshold_pos a).ne', sub_self, mul_zero, sub_zero] using
    trialSequence_asymptotic hS ha (collapseThreshold a)

theorem trialSequence_above_collapse (hS : S.N = 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : collapseThreshold a < b) :
    Tendsto (fun n : ℕ => energy a b (trialSequence hS n).2) atTop atBot := by
  have hneg : 1 - b / collapseThreshold a < 0 :=
    sub_neg.mpr ((one_lt_div (collapseThreshold_pos a)).mpr hb)
  have hm := (scale_tendsto (by norm_num : (0 : ℝ) < 2)).atTop_mul_const_of_neg hneg
  have h := (trialSequence_asymptotic hS ha b).add_atBot hm
  simpa only [sub_add_cancel] using h

theorem not_boundedBelow_of_gt_collapse {a b : ℝ} (ha : 0 ≤ a)
    (hb : collapseThreshold a < b) : ¬ BddBelow (allEnergies a b) := by
  rw [not_bddBelow_iff]
  intro c
  obtain ⟨n,hn⟩ := ((trialSequence_above_collapse triTorus_N ha hb).eventually
    (eventually_lt_atBot c)).exists
  exact ⟨_, ⟨_, (trialSequence triTorus_N n).2, rfl⟩, hn⟩

/-- The sharp threshold for the full class of admissible states. -/
theorem boundedBelow_iff_le_collapse {a b : ℝ} (ha : 0 ≤ a) :
    BddBelow (allEnergies a b) ↔ b ≤ collapseThreshold a := by
  exact ⟨fun h => le_of_not_gt (fun hb => not_boundedBelow_of_gt_collapse ha hb h),
    boundedBelow_of_le_collapse ha⟩

theorem isGLB_at_collapse {a : ℝ} (ha : 0 ≤ a) :
    IsGLB (allEnergies a (collapseThreshold a)) 0 := by
  constructor
  · rintro e ⟨T,u,rfl⟩
    exact (energy_pos_at_collapse u ha).le
  · intro c hc
    exact ge_of_tendsto (trialSequence_at_collapse triTorus_N ha)
      (Eventually.of_forall fun n => hc ⟨_, (trialSequence triTorus_N n).2, rfl⟩)

theorem sInf_at_collapse {a : ℝ} (ha : 0 ≤ a) :
    sInf (allEnergies a (collapseThreshold a)) = 0 := by
  apply (isGLB_at_collapse ha).csInf_eq
  exact ⟨_, ⟨_, (trialSequence triTorus_N 1).2, rfl⟩⟩

/-- Theorem 1(iii), with the planar integral identity for the critical
coupling and nonattainment formulated over all positive fluxes. -/
theorem collapse_theorem {a : ℝ} (ha : 0 ≤ a) :
    collapseThreshold a = (2 * ∫ z : Plane, F a ‖z‖ * Real.exp (-(2 * π) * ‖z‖ ^ 2))⁻¹ ∧
    0 < collapseThreshold a ∧
    (∀ b : ℝ, BddBelow (allEnergies a b) ↔ b ≤ collapseThreshold a) ∧
    IsGLB (allEnergies a (collapseThreshold a)) 0 ∧
    sInf (allEnergies a (collapseThreshold a)) = 0 ∧
    0 ∉ allEnergies a (collapseThreshold a) ∧
    collapseThreshold 0 = 2 * Real.sqrt 2 :=
  ⟨collapseThreshold_eq_plane ha, collapseThreshold_pos a, fun _ => boundedBelow_iff_le_collapse ha,
    isGLB_at_collapse ha, sInf_at_collapse ha, zero_not_mem_at_collapse ha,
    collapseThreshold_zero⟩

end Vortex
end
