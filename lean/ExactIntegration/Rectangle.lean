import ExactIntegration.RectangleLine
import ExactIntegration.RectangleTheta

/-!
# One-flux rectangles with diverging aspect ratio

A first-moment identity supplies a uniform majorant for the difference
of the two theta sums. This retains the cancellation at the singular end
of the zero-thickness Gaussian mixture.
-/

noncomputable section
open MeasureTheory Set Filter Topology Real
open TriangularVortexLattices.ExactEnergy
namespace Vortex.Rectangle

open SQ SQ.Torus

private def delta (T : Torus) (u : ℝ) := theta T (G 1) - theta T (G (1+u/π))

private theorem delta_bounds (T : Torus) (hT : T.N = 1) {u : ℝ} (hu : 0 < u) :
    0 ≤ delta T u ∧ (2*π+u) * delta T u ≤ 2*u * theta T (G 1) := by
  have hp : 0 < 1+u/π := by positivity
  have h₀ : 0 ≤ delta T u := sub_nonneg.mpr
    ((summable_G T hp).tsum_le_tsum
      (fun k => G_anti (sk_nonneg T k) (le_add_of_nonneg_right (by positivity)))
      (summable_G T one_pos))
  have h₁ : delta T u ≤ theta T (G 1) :=
    sub_le_self _ (tsum_nonneg fun _ => (G_pos _ _).le)
  have h₂ : delta T u ≤ u * theta T (fun x => x * G 1 x) := by
    rw [delta,theta,theta,theta,← (summable_G T one_pos).tsum_sub (summable_G T hp),← tsum_mul_left]
    refine ((summable_G T one_pos).sub (summable_G T hp)).tsum_le_tsum ?_
      ((summable_x_G T one_pos).mul_left u)
    intro k
    let x := sk T k
    have he : G (1+u/π) x = Real.exp (-u*x) * G 1 x := by
      rw [G, G, ← exp_add]
      congr 1
      have hπ := pi_pos
      field_simp
      ring
    change G 1 x - G (1+u/π) x ≤ u * (x * G 1 x)
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right (add_one_le_exp (-u*x)) (G_pos 1 x).le]
  obtain ⟨v⟩ := state_nonempty T
  have he := gaussian_first_moment v
  simp only [spectrum, q_one_flux v hT, mul_one] at he
  change 2 * π * theta T (fun x => x * G 1 x) = theta T (G 1) at he
  exact ⟨h₀, by linarith only [mul_le_mul_of_nonneg_left h₁ hu.le,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*π by positivity), congrArg (u * ·) he]⟩

private def mix (a ε u : ℝ) := ε * (delta (torus ε) u * nuDensity a u)

private theorem mix_integral {a : ℝ} (ha : 0 ≤ a) (ε : ℝ) :
    (∫ u in Ioi (0:ℝ), mix a ε u) =
      ε * theta (torus ε) (fun x => F a (√x) * G 1 x) := by
  unfold mix delta
  rw [integral_const_mul,theta_FG_integral _ ha one_pos]

private theorem mix_measurable (a ε : ℝ) : Measurable (mix a ε) := by
  have hm : Measurable (fun u : ℝ => theta (torus ε) (G (1 + u/π))) := by
    unfold theta
    apply Measurable.tsum
    intro k
    unfold G
    fun_prop
  unfold mix delta nuDensity
  fun_prop

private theorem mix_limit (a : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun ε => mix a ε u) (𝓝[>] 0) (𝓝 (kernel a u)) := by
  have he : 1 / √(1 + u/π) = √π / √(π+u) := by
    rw [show 1 + u/π = (π+u)/π by have := pi_pos; field_simp, sqrt_div (by positivity)]
    field_simp
  have h := ((gaussian_limit one_pos).sub (gaussian_limit (show 0 < 1+u/π by positivity))).mul_const
    (nuDensity a u)
  rw [sqrt_one,div_one,he] at h
  exact h.congr' (Eventually.of_forall fun ε => by unfold mix delta; ring)

theorem dipole_limit {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun ε => ε * theta (torus ε) (fun x => F a (√x) * G 1 x))
      (𝓝[>] 0) (𝓝 (1 / (π + √π*a))) := by
  have hc := gaussian_limit one_pos
  rw [sqrt_one,div_one] at hc
  have hb : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
      ‖mix a ε u‖ ≤ 4 * collapseKernel a u := by
    filter_upwards [self_mem_nhdsWithin, hc.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
      with ε hε hε'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    change 0 < ε at hε
    obtain ⟨hn,hd⟩ := delta_bounds _ (flux ε) hu
    have hν : 0 ≤ nuDensity a u := by unfold nuDensity; positivity
    rw [mix,Real.norm_of_nonneg (by positivity),collapseKernel,← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hν
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    change ε * theta (torus ε) (G 1) < 2 at hε'
    linarith only [mul_le_mul_of_nonneg_left hd hε.le, mul_lt_mul_of_pos_left hε' hu]
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := mix a) (f := kernel a) (fun u => 4 * collapseKernel a u)
    (Eventually.of_forall fun ε => (mix_measurable a ε).aestronglyMeasurable)
    hb ((collapseKernel_integrable a).const_mul _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using mix_limit a hu)
  simp_rw [mix_integral ha,kernel_integral ha] at h
  exact h

/-- The rectangle asymptotic of §4 holds for every choice of phase on each torus. -/
theorem energy_limit {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (v : ∀ ε, State (torus ε)) :
    Tendsto (fun ε => ε * energy a b (v ε)) (𝓝[>] 0) (𝓝 (1 - b / (π + √π*a))) := by
  have h := (gaussian_limit one_pos).sub ((dipole_limit ha).const_mul b)
  rw [sqrt_one, div_one, ← mul_div_assoc, mul_one] at h
  refine h.congr' (Eventually.of_forall fun ε => ?_)
  dsimp only
  rw [energy_affine _ ha]
  simp only [spectrum, dipole, theta, q_one_flux _ (flux ε), mul_one]
  ring

theorem energy_limit_integral {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (v : ∀ ε, State (torus ε)) :
    Tendsto (fun ε => ε * energy a b (v ε)) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, (1 - b * F a |x|) * exp (-π*x^2))) := by
  rw [line_integral ha]
  exact energy_limit ha b v


end Vortex.Rectangle
