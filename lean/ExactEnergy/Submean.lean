import SQ.A.Torus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Isometry

/-!
# The Gaussian estimate for a Landau-level pair

The holomorphic lift of the two translated wave functions is squared before
taking the circle average. This yields the estimate for their density directly
from the complex mean-value theorem. Integrating the rotated averages preserves
Lebesgue measure and avoids a polar-coordinate change at the origin.
-/

open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate

namespace TriangularVortexLattices.ExactEnergy
noncomputable section

/-- The two-body density at fixed centre and relative displacement. -/
def pairDensity (u : ℂ → ℂ) (z y : ℂ) : ℝ := ‖u (z + y / 2) * u (z - y / 2)‖ ^ 2

lemma pairDensity_zero (u : ℂ → ℂ) (z : ℂ) : pairDensity u z 0 = ‖u z‖ ^ 4 := by
  simp [pairDensity]
  ring

lemma pairDensity_le {u : ℂ → ℂ} {M : ℝ} (hM : ∀ z, ‖u z‖ ≤ M) (z y : ℂ) :
    pairDensity u z y ≤ M ^ 4 := by
  have h : 0 ≤ M := (norm_nonneg _).trans (hM z)
  rw [pairDensity, norm_mul, show M ^ 4 = (M * M) ^ 2 by ring]
  gcongr <;> apply hM

private def pairLift (u : ℂ → ℂ) (z y : ℂ) : ℂ :=
  (SQ.hf u (z + y / 2) * SQ.hf u (z - y / 2)) ^ 2

private lemma pairLift_norm (u : ℂ → ℂ) (z y : ℂ) :
    ‖pairLift u z y‖ = pairDensity u z y * Real.exp (2 * π * ‖z‖ ^ 2 + π / 2 * ‖y‖ ^ 2) := by
  have h := parallelogram_law_with_norm ℝ z (y / 2)
  rw [norm_div, Complex.norm_ofNat] at h
  have h' : 2 * π * ‖z‖ ^ 2 + π / 2 * ‖y‖ ^ 2 =
      (π * ‖z + y / 2‖ ^ 2 / 2 + π * ‖z - y / 2‖ ^ 2 / 2) +
        (π * ‖z + y / 2‖ ^ 2 / 2 + π * ‖z - y / 2‖ ^ 2 / 2) := by
    linear_combination -π * h
  rw [h', Real.exp_add, Real.exp_add]
  simp only [pairLift, SQ.hf, pairDensity, norm_pow, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  ring

/-- Submean estimate on rotations of a fixed displacement, with Gaussian weight. -/
lemma pairDensity_submean {u : ℂ → ℂ} (hu : SQ.IsLLL u) (z y : ℂ) (c : ℝ) :
    pairDensity u z 0 * Real.exp (-(c + π / 2) * ‖y‖ ^ 2) ≤
      Real.circleAverage (fun w => pairDensity u z (w * y) * Real.exp (-c * ‖w * y‖ ^ 2)) 0 1 := by
  have hh : Differentiable ℂ (SQ.hf u) := hu
  have hd : Differentiable ℂ (fun w => pairLift u z (w * y)) := by
    unfold pairLift
    fun_prop
  have hm := Real.norm_circleAverage_le_circleAverage_norm
    (f := fun w => pairLift u z (w * y)) (c := 0) (R := 1)
  rw [hd.diffContOnCl.circleAverage, zero_mul, pairLift_norm, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero] at hm
  let a := Real.exp (-(c + π / 2) * ‖y‖ ^ 2 - 2 * π * ‖z‖ ^ 2)
  have h := mul_le_mul_of_nonneg_left hm (le_of_lt (show 0 < a from Real.exp_pos _))
  calc
    _ = a * (pairDensity u z 0 * Real.exp (2 * π * ‖z‖ ^ 2)) := by
      dsimp [a]
      rw [mul_left_comm, ← Real.exp_add, sub_add_cancel]
    _ ≤ a * Real.circleAverage (fun w => ‖pairLift u z (w * y)‖) 0 1 := h
    _ = _ := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro w hw
      have hn : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
      dsimp [a]
      rw [pairLift_norm, mul_left_comm, ← Real.exp_add, norm_mul, hn, one_mul]
      congr 2
      ring

lemma integral_gaussian_complex {c : ℝ} (hc : 0 < c) :
    ∫ x : ℂ, Real.exp (-c * ‖x‖ ^ 2) = π / c := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) hc]
  simp [Complex.finrank_real_complex]

lemma integrable_gaussian_complex {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℂ => Real.exp (-c * ‖x‖ ^ 2)) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_gaussian_complex hc] at h0
  exact (div_pos Real.pi_pos hc).ne' h0

/-- Lebesgue measure on the plane is unchanged by taking circular averages. -/
lemma integral_rotations {g : ℂ → ℝ} (hg : Continuous g) (hi : Integrable g) :
    Integrable (fun y : ℂ => Real.circleAverage (fun w => g (w * y)) 0 1) ∧
    (∫ y : ℂ, Real.circleAverage (fun w => g (w * y)) 0 1) = ∫ y : ℂ, g y := by
  let f (t : ℝ) (y : ℂ) := g (rotation (Circle.exp t) y)
  have hf : Continuous (Function.uncurry f) := by
    simp only [f, rotation_apply, Circle.coe_exp]
    fun_prop
  have hfi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 (2 * π))).prod (volume : Measure ℂ)) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun t =>
        (rotation (Circle.exp t)).measurePreserving.integrable_comp_of_integrable hi
    · have eq : ∀ t, (∫ y : ℂ, ‖f t y‖) = ∫ y : ℂ, ‖g y‖ := fun t =>
        (rotation (Circle.exp t)).measurePreserving.integral_comp
          (rotation (Circle.exp t)).toHomeomorph.measurableEmbedding (fun y => ‖g y‖)
      simp only [Function.uncurry_apply_pair, eq]
      exact integrable_const _
  have heq (y : ℂ) : Real.circleAverage (fun w => g (w * y)) 0 1 =
      (2 * π)⁻¹ * ∫ t in Ioc 0 (2 * π), f t y := by
    simp only [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le
      Real.two_pi_pos.le, circleMap_zero, Complex.ofReal_one, one_mul, f, rotation_apply,
      Circle.coe_exp]
  simp_rw [heq]
  refine ⟨hfi.integral_prod_right.const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_integral_swap hfi]
  have eq (t : ℝ) : (∫ y : ℂ, f t y) = ∫ y : ℂ, g y :=
    (rotation (Circle.exp t)).measurePreserving.integral_comp
      (rotation (Circle.exp t)).toHomeomorph.measurableEmbedding g
  simp_rw [eq]
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']

lemma integrable_pairDensity {u : ℂ → ℂ} (hu : Continuous u) {M c : ℝ}
    (hM : ∀ z, ‖u z‖ ≤ M) (hc : 0 < c) (z : ℂ) :
    Integrable (fun y : ℂ => pairDensity u z y * Real.exp (-c * ‖y‖ ^ 2)) := by
  refine ((integrable_gaussian_complex hc).const_mul (M ^ 4)).mono' ?_ ?_
  · unfold pairDensity
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold pairDensity; positivity)]
    exact mul_le_mul_of_nonneg_right (pairDensity_le hM z y) (Real.exp_pos _).le

/-- Integrated submean inequality for a bounded lowest-Landau-level wave function. -/
theorem gaussian_pair_lower {u : ℂ → ℂ} (hu : SQ.IsLLL u) {M c : ℝ}
    (hM : ∀ z, ‖u z‖ ≤ M) (hc : 0 < c) (z : ℂ) :
    pairDensity u z 0 * (π / (c + π / 2)) ≤
      ∫ y : ℂ, pairDensity u z y * Real.exp (-c * ‖y‖ ^ 2) := by
  have huc := hu.cont
  have h' : 0 < c + π / 2 := by positivity
  obtain ⟨hi, he⟩ := integral_rotations (by unfold pairDensity; fun_prop)
    (integrable_pairDensity huc hM hc z)
  rw [← he, ← integral_gaussian_complex h', ← integral_const_mul]
  exact integral_mono ((integrable_gaussian_complex h').const_mul _) hi
    (fun y => pairDensity_submean hu z y c)

variable {T : SQ.Torus} {p : T.Phase}

set_option maxHeartbeats 1500000 in
/-- A quasi-periodic continuous state has bounded modulus on the whole plane. -/
lemma bounded_fn (u : SQ.Torus.Sp p) : ∃ M : ℝ, ∀ z, ‖u.fn z‖ ≤ M := by
  let f (q : ℝ × ℝ) := ‖u.fn ((q.1 : ℂ) * T.ω 0 + (q.2 : ℂ) * T.ω 1)‖
  have hu : Continuous u.fn := SQ.Torus.V_continuous (u : T.V p.χ)
  have hfc : Continuous f := by unfold f; fun_prop
  have h0 : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨x, _, hx⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (h0.prod h0) hfc.continuousOn
  refine ⟨f x, fun z => ?_⟩
  obtain ⟨a, b, hz⟩ := T.coords z
  have hm (t : ℝ) : Int.fract t ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hper : ‖u.fn (z - T.lat ![⌊a⌋, ⌊b⌋])‖ = ‖u.fn z‖ :=
    SQ.Torus.V_norm_periodic p.norm (u : T.V p.χ) _ _
  rw [← hper, hz]
  have he : (a : ℂ) * T.ω 0 + (b : ℂ) * T.ω 1 - T.lat ![⌊a⌋, ⌊b⌋] =
      ((Int.fract a : ℝ) : ℂ) * T.ω 0 + ((Int.fract b : ℝ) : ℂ) * T.ω 1 := by
    simp [SQ.Torus.lat, SQ.clat, Int.fract, -Int.self_sub_floor]
    ring
  rw [he]
  have hm' : f (Int.fract a, Int.fract b) ≤ f x := hx ⟨hm a, hm b⟩
  exact hm'

/-- Cell average of the two-body density at displacement `y`. -/
def correlation (u : SQ.Torus.Sp p) (y : ℂ) : ℝ :=
  SQ.cellAvg T.ω (fun z => pairDensity u.fn z y)

/-- Cell-integrated submean inequality, in terms of the Gaussian decay rate. -/
theorem gaussian_correlation_lower (u : SQ.Torus.Sp p) {c : ℝ} (hc : 0 < c) :
    correlation u 0 * (π / (c + π / 2)) ≤
      ∫ y : ℂ, correlation u y * Real.exp (-c * ‖y‖ ^ 2) := by
  have hu : SQ.IsLLL u.fn := (u : T.V p.χ).2.1
  have huc := hu.cont
  obtain ⟨M, hM⟩ := bounded_fn u
  let μ := (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  let z (q : ℝ × ℝ) : ℂ := (q.1 : ℂ) * T.ω 0 + (q.2 : ℂ) * T.ω 1
  have hq (y : ℂ) : Integrable (fun q => pairDensity u.fn (z q) y) μ := by
    refine (integrable_const (μ := μ) (M ^ 4)).mono' ?_ ?_
    · unfold z pairDensity
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards with q
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold pairDensity; positivity)]
      exact pairDensity_le hM _ _
  have heq (y : ℂ) : correlation u y = ∫ q, pairDensity u.fn (z q) y ∂μ := by
    rw [integral_prod _ (hq y)]
    simp only [correlation, SQ.cellAvg, z, intervalIntegral.integral_of_le zero_le_one]
  let f (q : ℝ × ℝ) (y : ℂ) := pairDensity u.fn (z q) y * Real.exp (-c * ‖y‖ ^ 2)
  have hfi : Integrable (Function.uncurry f) (μ.prod (volume : Measure ℂ)) := by
    refine (((integrable_gaussian_complex hc).const_mul (M ^ 4)).comp_snd μ).mono' ?_ ?_
    · simp only [f, z, pairDensity]
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards with q
      change ‖pairDensity u.fn (z q.1) q.2 * Real.exp (-c * ‖q.2‖ ^ 2)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold pairDensity; positivity)]
      exact mul_le_mul_of_nonneg_right (pairDensity_le hM _ _) (Real.exp_pos _).le
  calc
    _ = ∫ q, pairDensity u.fn (z q) 0 * (π / (c + π / 2)) ∂μ := by
      rw [heq, integral_mul_const]
    _ ≤ ∫ q, ∫ y : ℂ, f q y ∂volume ∂μ :=
      integral_mono ((hq 0).mul_const _) hfi.integral_prod_left
        (fun q => gaussian_pair_lower hu hM hc (z q))
    _ = _ := by
      rw [integral_integral_swap hfi]
      apply integral_congr_ae
      filter_upwards with y
      simp only [f, heq, integral_mul_const]

/-- The two-particle inequality in the normalization of §4.2. -/
theorem gaussian_correlation_sigma (u : SQ.Torus.Sp p) {σ : ℝ} (hσ : 1 < σ) :
    (σ - 1) * (2 / (1 + σ)) * correlation u 0 ≤
      ∫ y : ℂ, correlation u y * Real.exp (-(π / (σ - 1)) * ‖y‖ ^ 2) := by
  have hc : 0 < π / (σ - 1) := div_pos Real.pi_pos (by linarith)
  have h : 0 < σ - 1 := by linarith
  have hs : 0 < 1 + σ := by linarith
  have e : π / (π / (σ - 1) + π / 2) = (σ - 1) * (2 / (1 + σ)) := by
    have hp := Real.pi_pos
    field_simp
    ring
  rw [← e, mul_comm]
  exact gaussian_correlation_lower u hc

end
end TriangularVortexLattices.ExactEnergy
