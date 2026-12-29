import ExactFourier.Origin
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# A uniform polynomial bound from the weighted mass of a plane field

Magnetic recentering and averaging the square of the holomorphic lift
over unit rotations control all points by one weighted mass. Its expectation
under the random origin is independent of the cell and the field.
-/

open SQ SQ.Torus MeasureTheory Set Filter TriangularVortexLattices.ExactEnergy
open scoped Real Topology

namespace Vortex
noncomputable section

set_option maxHeartbeats 550000

def planeWeight (z : ℂ) : ℝ := ((1 + ‖z‖) ^ 4)⁻¹

lemma planeWeight_pos (z : ℂ) : 0 < planeWeight z := by unfold planeWeight; positivity

lemma continuous_planeWeight : Continuous planeWeight :=
  Continuous.inv₀ (f := fun z : ℂ => (1 + ‖z‖)^4) (by fun_prop) (fun _ => by positivity)

lemma integrable_planeWeight : Integrable planeWeight := by
  have h := integrable_one_add_norm (E := ℂ) (μ := volume) (r := (↑(4 : ℕ) : ℝ))
    (by norm_num [Complex.finrank_real_complex])
  exact h.congr (ae_of_all _ fun z => by
    dsimp only
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast]; rfl)

def weightedMass (f : ℂ → ℂ) := ∫ z, planeWeight z * ‖f z‖ ^ 2

lemma weightedMass_nonneg (f : ℂ → ℂ) : 0 ≤ weightedMass f :=
  integral_nonneg fun z => mul_nonneg (planeWeight_pos z).le (sq_nonneg _)

lemma integrable_weightedDensity {f : ℂ → ℂ} (hc : Continuous f)
    {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B) :
    Integrable (fun z => planeWeight z * ‖f z‖ ^ 2) := by
  refine (integrable_planeWeight.mul_const (B^2)).mono'
    ((continuous_planeWeight.mul (hc.norm.pow 2)).aestronglyMeasurable) ?_
  filter_upwards with z
  have hp := planeWeight_pos z
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb z) 2) hp.le

def submeanConstant := ∫ y : ℂ, planeWeight y * Real.exp (-π * ‖y‖ ^ 2)

lemma submean_integrable :
    Integrable (fun y : ℂ => planeWeight y * Real.exp (-π * ‖y‖ ^ 2)) := by
  have hc := continuous_planeWeight
  refine integrable_planeWeight.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with y
  have hp := planeWeight_pos y
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hp.le (Real.exp_le_one_iff.mpr (by
    rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))

lemma submeanConstant_pos : 0 < submeanConstant := by
  have hc := continuous_planeWeight
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop) submean_integrable
    (fun y => mul_nonneg (planeWeight_pos y).le (Real.exp_pos _).le) ?_
  exact (mul_pos (planeWeight_pos _) (Real.exp_pos _)).ne'

private lemma lift_sq_norm (f : ℂ → ℂ) (w : ℂ) :
    ‖hf f w ^ 2‖ = ‖f w‖ ^ 2 * Real.exp (π * ‖w‖ ^ 2) := by
  rw [norm_pow,hf,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    sq (Real.exp _),← Real.exp_add,add_halves]

private lemma origin_submean {f : ℂ → ℂ} (hu : IsLLL f) (y : ℂ) :
    ‖f 0‖ ^ 2 * (planeWeight y * Real.exp (-π * ‖y‖ ^ 2)) ≤
      Real.circleAverage (fun w => planeWeight (w*y) * ‖f (w*y)‖ ^ 2) 0 1 := by
  have hh : Differentiable ℂ (hf f) := hu
  have hd : Differentiable ℂ (fun w => hf f (w*y) ^ 2) := by fun_prop
  have hm := Real.norm_circleAverage_le_circleAverage_norm
    (f := fun w => hf f (w*y) ^ 2) (c := 0) (R := 1)
  rw [hd.diffContOnCl.circleAverage,zero_mul,lift_sq_norm] at hm
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero,mul_one] at hm
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left hm (mul_nonneg (planeWeight_pos y).le
    (Real.exp_pos _).le)).trans_eq ?_
  rw [← smul_eq_mul,← Real.circleAverage_fun_smul]
  apply Real.circleAverage_congr_sphere
  intro w hw
  have hn : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
  simp only [lift_sq_norm,smul_eq_mul,planeWeight,norm_mul,hn,one_mul]
  rw [neg_mul,Real.exp_neg]
  field_simp

lemma zero_le_weightedMass {f : ℂ → ℂ} (hu : IsLLL f) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B) :
    ‖f 0‖ ^ 2 * submeanConstant ≤ weightedMass f := by
  obtain ⟨hi,he⟩ := integral_rotations (g := fun z => planeWeight z * ‖f z‖ ^ 2)
    (continuous_planeWeight.mul (hu.cont.norm.pow 2))
    (integrable_weightedDensity hu.cont hb)
  rw [weightedMass,← he,submeanConstant,← integral_const_mul]
  exact integral_mono (submean_integrable.const_mul _) hi (origin_submean hu)

lemma planeWeight_shift (y z : ℂ) :
    planeWeight y ≤ (1+‖z‖)^4 * planeWeight (y+z) := by
  have he : 1+‖y+z‖ ≤ (1+‖y‖)*(1+‖z‖) := by
    nlinarith [norm_add_le y z,norm_nonneg y,norm_nonneg z]
  unfold planeWeight
  rw [← one_div, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he 4

/-- The global growth estimate has a universal constant for all period lattices. -/
theorem weightedMass_control {f : ℂ → ℂ} (hu : IsLLL f) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B)
    (z : ℂ) : ‖f z‖ ^ 2 ≤ weightedMass f / submeanConstant * (1+‖z‖)^4 := by
  have h := isLLL_magTrans (-z) hu
  have hB (y : ℂ) : ‖magTrans (-z) f y‖ ≤ B := by rw [norm_magTrans]; apply hb
  have hx := zero_le_weightedMass h hB
  rw [norm_magTrans,sub_neg_eq_add,zero_add] at hx
  rw [div_mul_eq_mul_div,le_div_iff₀ submeanConstant_pos]
  refine hx.trans ?_
  rw [weightedMass,weightedMass,← integral_add_right_eq_self (fun y => planeWeight y * ‖f y‖^2) z,
    ← integral_mul_const]
  refine integral_mono (integrable_weightedDensity h.cont hB)
    (((integrable_weightedDensity hu.cont hb).comp_add_right z).mul_const _) ?_
  intro y
  dsimp only
  rw [norm_magTrans,sub_neg_eq_add]
  exact (mul_le_mul_of_nonneg_right (planeWeight_shift y z) (sq_nonneg _)).trans_eq (by ring)

variable {T : Torus}

lemma originField_bounded (u : State T) : ∃ B : ℝ, ∀ p z, ‖originField u p z‖ ≤ B := by
  obtain ⟨B,hB⟩ := bounded_fn u.u
  refine ⟨B,fun p z => ?_⟩
  rw [originField,norm_magTrans]
  apply hB

private lemma origin_weighted_integrable (u : State T) :
    Integrable (fun p : (ℝ × ℝ) × ℂ => planeWeight p.2 * ‖originField u p.1 p.2‖ ^ 2)
      (mu01.prod (volume : Measure ℂ)) := by
  have := uniform_mu01
  obtain ⟨B,hB⟩ := originField_bounded u
  refine ((integrable_planeWeight.mul_const (B^2)).comp_snd mu01).mono'
    (((continuous_planeWeight.comp continuous_snd).mul ((continuous_originField u).norm.pow 2)).aestronglyMeasurable) ?_
  filter_upwards with p
  have hp := planeWeight_pos p.2
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB _ _) 2) hp.le

theorem origin_weightedMass_integrable (u : State T) :
    Integrable (fun p => weightedMass (originField u p)) mu01 :=
  (origin_weighted_integrable u).integral_prod_left

theorem origin_weightedMass_mean (u : State T) :
    (∫ p, weightedMass (originField u p) ∂mu01) = ∫ z, planeWeight z := by
  unfold weightedMass
  rw [integral_integral_swap (origin_weighted_integrable u)]
  simp_rw [integral_const_mul,origin_density_mean,mul_one]

theorem origin_weightedMass_tail (u : State T) (A : ℝ) :
    A * mu01.real {p | A ≤ weightedMass (originField u p)} ≤ ∫ z, planeWeight z := by
  rw [← origin_weightedMass_mean u]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => weightedMass_nonneg _)
    (origin_weightedMass_integrable u) A

end
end Vortex
