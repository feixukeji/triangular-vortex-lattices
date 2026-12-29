import ExactIntegration.TableSecond
import ExactIntegration.WindowTable
import ExactIntegration.Pseudopotential

/-!
# Certified numerical tables and unit conversions

The error is strictly smaller than half the last displayed digit for
each entry of Table 1. Table 2 uses the inward containment proved in
WindowTable. The absolute measurement examples use exactly the quoted
experimental input values.
-/

noncomputable section
open Real Set
namespace Vortex
namespace SingleTable

def Row (a b c g : ℝ) : Prop :=
  Rounded (b₁ a) b ∧ Rounded (b₂ a) c ∧
    100 * (1-b₁ a / b₂ a) ∈ Ioo (g - 0.0005) (g + 0.0005)

theorem row {a b c g : ℝ} (ha : 0 ≤ a) (hb : Rounded (b₁ a) b) (hc : Rounded (b₂ a) c)
    (hg : g + 0.0005 < 100)
    (h₁ : 100*(b+0.0000000005) < (100-(g-0.0005))*(c-0.0000000005))
    (h₂ : (100-(g+0.0005))*(c+0.0000000005) < 100*(b-0.0000000005)) : Row a b c g := by
  have hp := b₂_pos ha
  have h₃ := mul_lt_mul_of_pos_left hc.1 (show 0 < 100-(g-0.0005) by linarith)
  have h₄ := mul_lt_mul_of_pos_left hc.2 (show 0 < 100-(g+0.0005) by linarith)
  refine ⟨hb,hc,?_⟩
  rw [mem_Ioo]
  constructor
  · field_simp
    linarith [hb.2]
  · field_simp
    linarith [hb.1]

end SingleTable
open SingleTable

/-- Both thresholds and the relative gap, rounded to the precision of Table 1. -/
theorem single_threshold_table :
    Row 0 1.721467886 1.748890786 1.568 ∧
    Row 0.2 1.857749452 1.887432097 1.573 ∧
    Row 0.4 2.039028467 2.069503018 1.473 ∧
    Row 0.8 2.487826003 2.517817658 1.191 ∧
    Row 1.3 3.150695746 3.178457995 0.873 ∧
    Row 2 4.188472565 4.212465132 0.570 ∧
    Row 4 7.457973349 7.473777531 0.211 ∧
    Row 10 17.879710325 17.886834193 0.040 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact row (by norm_num) b₁_row_zero b₂_row_zero (by norm_num) (by norm_num) (by norm_num)
  · exact row (by norm_num) b₁_row_0_2 b₂_row_0_2 (by norm_num) (by norm_num) (by norm_num)
  · exact row (by norm_num) b₁_row_0_4 b₂_row_0_4 (by norm_num) (by norm_num) (by norm_num)
  · exact row (by norm_num) b₁_row_0_8 b₂_row_0_8 (by norm_num) (by norm_num) (by norm_num)
  · exact row (by norm_num) b₁_row_1_3 b₂_row_1_3 (by norm_num) (by norm_num) (by norm_num)
  · exact row (by norm_num) b₁_row_2 b₂_row_2 (by norm_num) (by norm_num) (by norm_num)
  · exact row (by norm_num) b₁_row_4 b₂_row_4 (by norm_num) (by norm_num) (by norm_num)
  · exact row (by norm_num) b₁_row_10 b₂_row_10 (by norm_num) (by norm_num) (by norm_num)

theorem thin_layer_pseudopotential_bounds :
    V₂ (b₁ 0) / V₀ (b₁ 0) ∈ Ioo 0.19435 0.19445 ∧
    V₂ (b₂ 0) / V₀ (b₂ 0) ∈ Ioo 0.20245 0.20255 := by
  have hs : 1.41421356 < √2 ∧ √2 < 1.41421357 := by
    rw [Real.lt_sqrt (by norm_num),Real.sqrt_lt' (by norm_num)]
    norm_num
  have h₁ := b₁_row_zero
  have h₂ := b₂_row_zero
  have hp : 0 < 8*(2*√2-b₁ 0) := by linarith [h₁.2,hs.1]
  have hq : 0 < 8*(2*√2-b₂ 0) := by linarith [h₂.2,hs.1]
  rw [pseudopotential_ratio,pseudopotential_ratio,mem_Ioo,mem_Ioo,
    lt_div_iff₀ hp,div_lt_iff₀ hp,lt_div_iff₀ hq,div_lt_iff₀ hq]
  constructor <;> constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,hs.1,hs.2]

/-- The thickness and scattering values in the dysprosium example.
These are scalar conversions for the perpendicular model. -/
theorem dysprosium_scale :
    √(2*π*(0.74*50.8)/140) ∈ Ioo 1.2985 1.2995 ∧
    scatteringBoundary 1.30 (b₁ 1.30) ∈ Ioo 0.19395 0.19405 ∧
    scatteringBoundary 1.30 (b₂ 1.30) ∈ Ioo 0.17475 0.17485 := by
  have h₁ := b₁_row_1_3
  have h₂ := b₂_row_1_3
  have hp := b₁_pos (show (0:ℝ) ≤ 1.30 by norm_num)
  have hq := b₂_pos (show (0:ℝ) ≤ 1.30 by norm_num)
  have hs := sqrt_pi_enclosure
  constructor
  · rw [mem_Ioo,Real.lt_sqrt (by norm_num),Real.sqrt_lt' (by norm_num)]
    constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
  rw [scatteringBoundary,scatteringBoundary,mem_Ioo,mem_Ioo]
  constructor <;> constructor <;> field_simp <;>
    linarith [h₁.1,h₁.2,h₂.1,h₂.2,hs.1,hs.2]

end Vortex
