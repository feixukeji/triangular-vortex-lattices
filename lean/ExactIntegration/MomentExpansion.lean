import ExactIntegration.ProfileExpansion
import ExactIntegration.Window

/-!
# Quantitative large-thickness moment estimates

Normalize all moments by √π a and write t = (a R₁)². Consecutive
differences of the recurrence bound both t M₁ and t² M₂ uniformly.
This recovers the first correction to the limiting response and a
rigorous remainder estimate at the next order.
-/

noncomputable section

open SQ Real Set Filter Topology
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates
namespace Vortex

def scaledMoment (a : ℝ) (j : ℕ) := √π * a * moment a 1 j

theorem scaledMoment_pos {a : ℝ} (ha : 0 < a) (j : ℕ) :
    0 < scaledMoment a j := mul_pos (by positivity) (moment_pos ha.le one_pos j)

private theorem scaledMoment_lt {a : ℝ} (ha : 0 < a) (j : ℕ) :
    scaledMoment a (j+1) < scaledMoment a j :=
  mul_lt_mul_of_pos_left (moment_succ_lt ha.le one_pos j) (by positivity)

theorem scaledMoment_recurrence {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (j+1 : ℝ) * scaledMoment a (j+1) = (j+1/2 : ℝ) * scaledMoment a j -
    (a * R 1)^2 + (a * R 1)^2 * ∑ i ∈ Finset.range (j+1), scaledMoment a i := by
  unfold scaledMoment
  rw [← Finset.mul_sum]
  have h : √π * a * (a * R 1 * R 1 / √π) = (a * R 1)^2 := by field_simp
  linear_combination √π * a * moment_recurrence ha.le one_pos j - h

private theorem algebraic_moment_bound {t m₀ m₁ m₂ m₃ : ℝ}
    (ht : 0 ≤ t) (_h₀ : 0 < m₀) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hl₁ : m₁ < m₀) (hl₂ : m₂ < m₁) (hl₃ : m₃ < m₂)
    (hm : m₀ ≤ 1)
    (hr₀ : t*(1-m₀) = m₀/2-m₁)
    (hr₁ : t*m₁ = m₀/2-2.5*m₁+2*m₂)
    (hr₂ : t*m₂ = 1.5*m₁-4.5*m₂+3*m₃) :
    |t^2 * (m₀-1) + t/2| ≤ 1 ∧ |t^2 * m₁ - t/2| ≤ 2 ∧ |t^2 * m₂| ≤ 1 := by
  have h₃ : t*m₁ ≤ 1/2 := by linarith
  have h₄ : t*m₂ ≤ 1.5*m₁ := by linarith
  have h₅ := mul_le_mul_of_nonneg_left h₄ ht
  have h₆ := mul_nonneg ht h₁.le
  have h₇ := mul_nonneg ht h₂.le
  have h₈ := mul_le_mul_of_nonneg_left hl₂.le ht
  have h₉ := congrArg (fun x => t*x) hr₀
  have h₁₀ := congrArg (fun x => t*x) hr₁
  simp only [abs_le]
  constructor
  · constructor <;> linarith only [hr₀,h₉,h₃,h₆,h₁,hl₁,hm]
  constructor
  · constructor <;> linarith only [hr₀,h₁₀,h₃,h₆,h₇,h₈,h₁,hl₁,hm]
  · constructor <;> linarith only [h₅,h₃,mul_nonneg (sq_nonneg t) h₂.le]

theorem scaledMoment_bound {a : ℝ} (ha : 0 < a) :
    let t := (a * R 1)^2
    |t^2 * (scaledMoment a 0 - 1) + t/2| ≤ 1 ∧
    |t^2 * scaledMoment a 1 - t/2| ≤ 2 ∧ |t^2 * scaledMoment a 2| ≤ 1 := by
  have hr₀ := scaledMoment_recurrence ha 0
  have hr₁ := scaledMoment_recurrence ha 1
  have hr₂ := scaledMoment_recurrence ha 2
  norm_num [Finset.sum_range_succ] at hr₀ hr₁ hr₂
  have hm : scaledMoment a 0 ≤ 1 := by
    have he := scaled_moment_sum_le_one ha one_pos
    rw [mul_add] at he
    exact le_trans (le_add_of_nonneg_right (scaledMoment_pos ha 1).le) he
  exact algebraic_moment_bound (sq_nonneg _) (scaledMoment_pos ha 0) (scaledMoment_pos ha 1)
    (scaledMoment_pos ha 2) (scaledMoment_lt ha 0) (scaledMoment_lt ha 1)
    (scaledMoment_lt ha 2) hm (by linarith) (by linarith) (by linarith)

open SquareBounds

theorem QuadraticAtZero.eval_bound {f : ℝ → ℝ} {d L : ℝ} (h : QuadraticAtZero f d L)
    {a y : ℝ} (ha : 0 < a) (he : Eval a f y) :
    |√π * a * y - scaledMoment a 0 - d * scaledMoment a 1| ≤ L * scaledMoment a 2 := by
  have hp (j : ℕ) : Eval a (fun u => u^j) (moment a 1 j) :=
    ⟨integrableOn_moment ha.le one_pos j,rfl⟩
  have hh := (he.sub (hp 0)).sub ((hp 1).mul d)
  have hm := (hp 2).mul L
  have hb : |y - moment a 1 0 - d * moment a 1 1| ≤ L * moment a 1 2 := by
    rw [← hh.2,← hm.2]
    refine le_trans (MeasureTheory.abs_integral_le_integral_abs) ?_
    apply MeasureTheory.setIntegral_mono_on hh.1.abs hm.1 measurableSet_Ioi
    intro z hz
    have hl := lambdaDensity_pos a one_pos hz
    dsimp only
    rw [pow_zero,pow_one,abs_mul,abs_of_pos hl]
    exact mul_le_mul_of_nonneg_right (h.error _ ⟨s_pos hz,(s_lt_one hz).le⟩) hl.le
  have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ √π * a by positivity)
  rw [← abs_of_nonneg (show 0 ≤ √π * a by positivity),← abs_mul] at h₁
  unfold scaledMoment
  convert h₁ using 1
  · congr 1; ring
  · rw [abs_of_nonneg (show 0 ≤ √π * a by positivity)]; ring

private theorem response_algebra {d L t q m₀ m₁ m₂ : ℝ} (hL : 0 ≤ L)
    (h₀ : |t^2 * (m₀-1) + t/2| ≤ 1)
    (h₁ : |t^2 * m₁ - t/2| ≤ 2)
    (h₂ : |t^2 * m₂| ≤ 1)
    (he : |q - m₀ - d*m₁| ≤ L*m₂) :
    |t^2 * (q-1) + (1-d)/2*t| ≤ 1 + |d| * 2 + L := by
  have h : |t^2 * (q - m₀ - d*m₁)| ≤ L := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right hL ((le_abs_self _).trans h₂)
  rw [show t^2 * (q-1) + (1-d)/2*t = t^2 * (m₀-1) + t/2 + d*(t^2*m₁-t/2) +
    t^2 * (q - m₀ - d*m₁) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add h₀ (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)))) h)

theorem QuadraticAtZero.response_bound {f : ℝ → ℝ} {d L : ℝ} (h : QuadraticAtZero f d L)
    {a y : ℝ} (ha : 0 < a) (he : Eval a f y) :
    let t := (a*R 1)^2
    |t^2 * (√π * a * y - 1) + (1-d)/2*t| ≤ 1 + |d| * 2 + L := by
  obtain ⟨h₀,h₁,h₂⟩ := scaledMoment_bound ha
  exact response_algebra h.nonneg h₀ h₁ h₂ (h.eval_bound ha he)

end Vortex
