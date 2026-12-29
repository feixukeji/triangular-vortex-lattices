import ExactIntegration.SquareThickness
import ExactEnergy.Sharpness

/-!
# Scattering lengths at the collapse threshold

Substitution by x = a y in the scalar collapse integral yields a bounded
factor times the probability density 1/y² on (1,∞). This also gives the
large-thickness limit without a logarithmic asymptotic estimate.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology
open TriangularVortexLattices.ExactEnergy
namespace Vortex

theorem physical_boundedBelow_iff {a aS d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hp : 0 < aS + 2*d) :
    BddBelow (allEnergies a (physicalB a aS d)) ↔
      scatteringBoundary a (collapseThreshold a) ≤ aS / d := by
  rw [boundedBelow_iff_le_collapse ha,physicalB_le_iff hd hp (collapseThreshold_pos a)]

private def scaledCollapse (a y : ℝ) : ℝ :=
  (1 - 2 * π / (a^2 * (y^2 - 1) + 2 * π)) * (1 / y^2)

private theorem scaledCollapse_eq_integral {a : ℝ} (ha : 0 < a) :
    √π * a / collapseThreshold a = ∫ y in Ioi (1 : ℝ), scaledCollapse a y := by
  have h := integral_comp_mul_left_Ioi' (fun x => (x ^ 2 - a ^ 2) /
    ((x ^ 2 + 2 * π - a ^ 2) * x ^ 2 * √π)) 1 ha
  rw [smul_eq_mul,mul_one] at h
  rw [collapseThreshold,div_inv_eq_mul,collapseIntegral_substitution ha.le,
    ← h,← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : 1 < y := hy
  have hy₀ : 0 < y := zero_lt_one.trans hy'
  have hq : 0 < y^2-1 := by nlinarith
  have hq' : 0 < a^2 * (y^2-1) + 2 * π := by positivity
  rw [scaledCollapse,show (a*y)^2 + 2*π - a^2 = a^2 * (y^2-1) + 2*π by ring]
  field_simp
  ring

private theorem inverse_square_density :
    IntegrableOn (fun y : ℝ => 1 / y^2) (Ioi 1) ∧
      (∫ y in Ioi (1 : ℝ), 1 / y^2) = 1 := by
  have hp : ∀ y ∈ Ici (1 : ℝ), HasDerivAt (fun x => -1 / x) (1 / y^2) y := by
    intro y hy
    have h := (lt_of_lt_of_le zero_lt_one (show 1 ≤ y from hy)).ne'
    convert (hasDerivAt_const y (-1:ℝ)).div (hasDerivAt_id' y) h using 1
    ring
  have hn : ∀ y ∈ Ioi (1 : ℝ), 0 ≤ 1 / y^2 := fun _ _ => by positivity
  have hl : Tendsto (fun x : ℝ => -1/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hp hn hl,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hp hn hl]
  norm_num

theorem tendsto_collapseRatio :
    Tendsto (fun a => √π * a / collapseThreshold a) atTop (𝓝 1) := by
  have h : Tendsto (fun a => ∫ y in Ioi (1 : ℝ), scaledCollapse a y) atTop
      (𝓝 (∫ y in Ioi (1 : ℝ), 1 / y^2)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => 1 / y^2)
      _ _ inverse_square_density.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy' : 1 < y := hy
      have hq : 0 < y^2-1 := by nlinarith
      have ht : Tendsto (fun a : ℝ => 2*π / (a^2 * (y^2-1) + 2*π)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
          ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).atTop_mul_const hq))
      simpa only [scaledCollapse,sub_zero,one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const (1/y^2)
    · filter_upwards with a
      unfold scaledCollapse
      fun_prop
    · filter_upwards with a
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy' : 1 < y := hy
      have hq : 0 < y^2-1 := by nlinarith
      have h₁ : 2*π / (a^2 * (y^2-1) + 2*π) ≤ 1 :=
        (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
      have h₂ : 0 ≤ 1 - 2*π / (a^2 * (y^2-1) + 2*π) := sub_nonneg.mpr h₁
      rw [scaledCollapse,Real.norm_of_nonneg (mul_nonneg h₂ (by positivity))]
      exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  rw [inverse_square_density.2] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (scaledCollapse_eq_integral ha).symm

theorem tendsto_collapseThreshold_div :
    Tendsto (fun a => collapseThreshold a / (√π * a)) atTop (𝓝 1) := by
  simpa only [inv_div,inv_one] using tendsto_collapseRatio.inv₀ one_ne_zero

theorem tendsto_collapseScattering :
    Tendsto (fun a => scatteringBoundary a (collapseThreshold a)) atTop (𝓝 1) := by
  have h := (tendsto_collapseRatio.const_mul 3).sub_const 2
  norm_num at h
  exact h.congr (fun _ => by unfold scatteringBoundary; ring)

theorem eventually_collapse_lt_physicalB {aS d : ℝ} (hd : 0 < d) (hp : 0 < aS + 2*d)
    (hs : aS < d) : ∀ᶠ a in atTop, collapseThreshold a < physicalB a aS d := by
  filter_upwards [tendsto_collapseScattering.eventually (lt_mem_nhds
    ((div_lt_one hd).mpr hs))] with a h
  exact (physicalB_lt_iff hd hp (collapseThreshold_pos a)).mpr h

theorem eventually_unbounded_physical {aS d : ℝ} (hd : 0 < d) (hp : 0 < aS + 2*d)
    (hs : aS < d) : ∀ᶠ a in atTop, ¬ BddBelow (allEnergies a (physicalB a aS d)) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),eventually_collapse_lt_physicalB hd hp hs]
    with a ha h
  exact not_boundedBelow_of_gt_collapse ha h

theorem tendsto_squareScattering :
    Tendsto (fun a => scatteringBoundary a (b₂ a)) atTop (𝓝 1) := by
  have h := (tendsto_b₂Ratio.const_mul 3).sub_const 2
  norm_num at h
  exact h.congr (fun _ => by unfold scatteringBoundary b₂Ratio; ring)

theorem tendsto_b₁_div_b₂ :
    Tendsto (fun a => b₁ a / b₂ a) atTop (𝓝 1) := by
  have h := tendsto_b₂Ratio.div tendsto_b₁Ratio one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [Pi.div_apply,b₂Ratio,b₁Ratio]
  have hp := b₁_pos ha.le
  have hq := b₂_pos ha.le
  field_simp

theorem tendsto_b₂_div_b₁ :
    Tendsto (fun a => b₂ a / b₁ a) atTop (𝓝 1) := by
  simpa only [inv_div,inv_one] using tendsto_b₁_div_b₂.inv₀ one_ne_zero

end Vortex
