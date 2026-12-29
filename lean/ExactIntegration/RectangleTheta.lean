import Vortex.Residual
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The Gaussian limit on rectangular one-flux tori

The reciprocal lattice is εℤ × ε⁻¹ℤ. Apply the one-dimensional Poisson
identity only in the shrinking coordinate. The resulting two theta sums
each converge to their single central term.
-/

noncomputable section
open MeasureTheory Set Filter Topology Real
open TriangularVortexLattices.ExactEnergy
namespace Vortex.Rectangle

open SQ SQ.Torus

theorem area {ε : ℝ} (he : ε ≠ 0) : crs ε ((ε⁻¹:ℝ) * Complex.I) = 1 := by
  simp [crs, he]

def torus (ε : ℝ) : Torus :=
  if he : ε ≠ 0 then unitTorus ε ((ε⁻¹:ℝ) * Complex.I) (area he) else triTorus

theorem flux (ε : ℝ) : (torus ε).N = 1 := by
  unfold torus
  split <;> rfl

theorem radius_sq {ε : ℝ} (he : ε ≠ 0) (k : Label) :
    sk (torus ε) k = (ε * (k 0 : ℝ))^2 + (ε⁻¹ * (k 1 : ℝ))^2 := by
  have heq : (torus ε).ak k = ((ε * (k 0 : ℝ) : ℝ):ℂ) + (ε⁻¹ * (k 1 : ℝ) : ℝ) * Complex.I := by
    rw [torus,dite_eq_left he]
    simp only [ak, lat, clat, unitTorus, coe_basisOfLinearIndependentOfCardEqFinrank,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  rw [sk, heq, Complex.sq_norm, Complex.normSq_add_mul_I]

def line (σ : ℝ) := ∑' n : ℤ, G σ ((n:ℝ)^2)

theorem line_summable {σ : ℝ} (hσ : 0 < σ) : Summable (fun n : ℤ => G σ ((n:ℝ)^2)) := by
  have hi : Function.Injective (fun n : ℤ => (![n,0] : Label)) := by
    intro m n h
    simpa using congrFun h 0
  refine ((summable_G (torus 1) hσ).comp_injective hi).congr ?_
  intro n
  simp [radius_sq one_ne_zero]

theorem theta_factor {ε σ : ℝ} (he : 0 < ε) (hσ : 0 < σ) :
    theta (torus ε) (G σ) = line (σ * ε^2) * line (σ * (ε⁻¹)^2) := by
  have h₁ := line_summable (show 0 < σ * ε^2 by positivity)
  have h₂ := line_summable (show 0 < σ * (ε⁻¹)^2 by positivity)
  have hs := h₁.mul_of_nonneg h₂ (fun _ => (G_pos _ _).le) (fun _ => (G_pos _ _).le)
  rw [line,line,h₁.tsum_mul_tsum h₂ hs, ← (finTwoArrowEquiv ℤ).tsum_eq,theta]
  refine tsum_congr fun k => ?_
  change G σ (sk (torus ε) k) = G _ ((k 0 : ℝ)^2) * G _ ((k 1 : ℝ)^2)
  rw [radius_sq he.ne', G, G, G, ← Real.exp_add]
  congr 1
  ring

theorem line_inversion {σ : ℝ} (hσ : 0 < σ) : line σ = 1 / √σ * line σ⁻¹ := by
  have h := Real.tsum_exp_neg_mul_int_sq hσ
  simp only [line, G, sqrt_eq_rpow, ← neg_mul, ← div_eq_mul_inv, neg_div] at *
  exact h

theorem line_limit : Tendsto line atTop (𝓝 1) := by
  have h : ∀ n : ℤ, Tendsto (fun σ => G σ ((n:ℝ)^2)) atTop (𝓝 (if n = 0 then 1 else 0)) := by
    intro n
    by_cases hn : n = 0
    · simp [hn,G]
    rw [ite_eq_right hn]
    refine tendsto_exp_neg_atTop_nhds_zero.comp ?_
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    exact (tendsto_id.const_mul_atTop pi_pos).atTop_mul_const (sq_pos_of_ne_zero hn')
  have hh : ∀ᶠ σ in atTop, ∀ n : ℤ, ‖G σ ((n:ℝ)^2)‖ ≤ G 1 ((n:ℝ)^2) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with σ hσ n
    rw [Real.norm_of_nonneg (G_pos _ _).le]
    exact G_anti (sq_nonneg _) hσ
  have hz := (hasSum_ite_eq (0:ℤ) (1:ℝ)).tsum_eq
  unfold line
  simpa only [hz] using
    (tendsto_tsum_of_dominated_convergence (f := fun σ (n : ℤ) => G σ ((n:ℝ)^2))
      (g := fun n => if n = 0 then 1 else 0) (line_summable one_pos) h hh)

theorem gaussian_limit {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun ε => ε * theta (torus ε) (G σ)) (𝓝[>] 0) (𝓝 (1 / √σ)) := by
  have hs : Tendsto (fun ε : ℝ => (ε⁻¹)^2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have h₁ := line_limit.comp (hs.const_mul_atTop (inv_pos.mpr hσ))
  have h₂ := line_limit.comp (hs.const_mul_atTop hσ)
  have h := (h₁.mul h₂).const_mul (1 / √σ)
  rw [one_mul,mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0 < ε at he
  rw [theta_factor he hσ, line_inversion (show 0 < σ * ε^2 by positivity),
    sqrt_mul hσ.le, sqrt_sq he.le, mul_inv, ← inv_pow]
  simp only [Function.comp_apply]
  field_simp

end Vortex.Rectangle
