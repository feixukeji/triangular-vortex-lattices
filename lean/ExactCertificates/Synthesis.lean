import ExactCertificates.ColumnKernels
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Differentiation and jet extraction for the full ℓ¹ series

The majorant applies on each bounded open interval. This gives smooth
functions on all of ℝ, not just one-sided derivatives at zero, and
justifies extracting a jet at every interpolation node.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
namespace Interpolation

open Pole Set

abbrev Family := Index → ℝ → ℝ

def D : Family := fun i => direct (node i) (kind i)
def G : Family := fun i => dual (node i) (kind i)

theorem D_control (i : Index) : Controlled (D i) := (column_control _ _).1
theorem G_control (i : Index) : Controlled (G i) := (column_control _ _).2

def synthesis (a : Index → ℝ) (F : Family) (t : ℝ) := ∑' i, F i t * a i

variable {a : Index → ℝ} {K : ℝ} {F : Family}

private theorem local_majorant (hF : ∀ i, Controlled (F i)) (a : Index → ℝ)
    (k : ℕ) {t R : ℝ} (ht : |t| ≤ R) (i : Index) :
    ‖iteratedDeriv k (F i) t * a i‖ ≤ (14^k * 408 * Real.exp (14*R)) * |a i| := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hF i).local_bound k ht) (abs_nonneg _)

theorem series_summable (ha : HasSum (fun i => |a i|) K) (hF : ∀ i, Controlled (F i))
    (k : ℕ) (t : ℝ) : Summable (fun i => iteratedDeriv k (F i) t * a i) :=
  Summable.of_norm_bounded (ha.summable.mul_left _) (local_majorant hF a k (t := t) le_rfl)

private theorem series_step (ha : HasSum (fun i => |a i|) K) (hF : ∀ i, Controlled (F i))
    (k : ℕ) (t : ℝ) :
    HasDerivAt (fun y => ∑' i, iteratedDeriv k (F i) y * a i)
      (∑' i, iteratedDeriv (k+1) (F i) t * a i) t := by
  let R := |t|+1
  have ht : t ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun i y => iteratedDeriv k (F i) y * a i)
    (g' := fun i y => iteratedDeriv (k+1) (F i) y * a i)
    (ha.summable.mul_left (14^(k+1) * 408 * Real.exp (14*R)))
    isOpen_Ioo isPreconnected_Ioo ?_ ?_ ht (series_summable ha hF k t) ht
  · intro i y _
    have h := (contDiff_nat_iff_iteratedDeriv.mp ((hF i).smooth (k+1))).2 k (by omega)
    rw [iteratedDeriv_succ]
    exact (h y).hasDerivAt.mul_const _
  · exact fun i _ hy => local_majorant hF a (k+1) (abs_lt.mpr hy).le i

theorem synthesis_iterated (ha : HasSum (fun i => |a i|) K) (hF : ∀ i, Controlled (F i)) (k : ℕ) :
    iteratedDeriv k (synthesis a F) = fun t => ∑' i, iteratedDeriv k (F i) t * a i := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (series_step ha hF k t).deriv

theorem synthesis_hasSum (ha : HasSum (fun i => |a i|) K) (hF : ∀ i, Controlled (F i))
    (k : ℕ) (t : ℝ) :
    HasSum (fun i => iteratedDeriv k (F i) t * a i) (iteratedDeriv k (synthesis a F) t) := by
  rw [synthesis_iterated ha hF]
  exact (series_summable ha hF _ _).hasSum

theorem synthesis_smooth (ha : HasSum (fun i => |a i|) K) (hF : ∀ i, Controlled (F i)) (k : ℕ) :
    ContDiff ℝ k (synthesis a F) := by
  have hd (j : ℕ) : Differentiable ℝ (iteratedDeriv j (synthesis a F)) := by
    rw [synthesis_iterated ha hF]
    exact fun t => (series_step ha hF j t).differentiableAt
  exact contDiff_nat_iff_iteratedDeriv.mpr ⟨fun j _ => (hd j).continuous,fun j _ => hd j⟩

theorem synthesis_positive (ha : HasSum (fun i => |a i|) K) (hF : ∀ i, Controlled (F i))
    {t : ℝ} (ht : 0 ≤ t) : |synthesis a F t| ≤ 408*K := by
  have h := synthesis_hasSum ha hF 0 t
  simp only [iteratedDeriv_zero] at h
  rw [← Real.norm_eq_abs]
  apply h.norm_le_of_bounded (ha.mul_left 408)
  intro i
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hF i).positive_bound ht) (abs_nonneg _)

theorem synthesis_coordinate (ha : HasSum (fun i => |a i|) K) (hF : ∀ i, Controlled (F i))
    (m : ℤ) (b : Bool) :
    HasSum (fun i => coordinate (F i) m b * a i) (coordinate (synthesis a F) m b) := by
  have hv := synthesis_hasSum ha hF 0 m
  have hd := synthesis_hasSum ha hF 1 m
  simp only [iteratedDeriv_zero] at hv
  simp only [iteratedDeriv_one] at hd
  let q := Real.exp (jetRate m * m) / nodeQ (m%36)
  cases b
  · apply (hv.mul_left q).congr_fun
    intro i
    exact mul_assoc q (F i m) (a i)
  · apply ((hd.add (hv.mul_left (jetShift m))).mul_left q).congr_fun
    intro i
    change q * (deriv (F i) m + jetShift m * F i m) * a i = q * (_ + _)
    ring

def combined (σ : ℝ) (a : Index → ℝ) := signed σ (synthesis a D) (synthesis a G)

theorem combined_smooth (ha : HasSum (fun i => |a i|) K) (σ : ℝ) (k : ℕ) :
    ContDiff ℝ k (combined σ a) :=
  (synthesis_smooth ha D_control k).add (contDiff_const.mul (synthesis_smooth ha G_control k))

theorem combined_coordinate (ha : HasSum (fun i => |a i|) K) (σ : ℝ) (m : ℤ) (b : Bool) :
    HasSum (fun i => coordinate (fullColumn σ i) m b * a i) (coordinate (combined σ a) m b) := by
  have hd := synthesis_coordinate ha D_control m b
  have hg := synthesis_coordinate ha G_control m b
  have h₁ := (synthesis_smooth ha D_control 1).differentiable (by simp)
  have h₂ := (synthesis_smooth ha G_control 1).differentiable (by simp)
  have hadd (x y : ℝ × ℝ) : project (x + σ • y) b = project x b + σ * project y b := by
    cases b <;> rfl
  rw [coordinate, combined, profileJet_signed h₁ h₂, hadd]
  apply (hd.add (hg.mul_left σ)).congr_fun
  intro i
  rw [coordinate, fullColumn, column_jet, hadd]
  change (coordinate (D i) m b + σ * coordinate (G i) m b) * a i = _
  ring

theorem synthesis_curvature (ha : HasSum (fun i => |a i|) K) {t : ℝ} (ht : 0 ≤ t) :
    (|iteratedDeriv 2 (synthesis a D) t| + |iteratedDeriv 2 (synthesis a G) t|) / 2 ≤ 40145*K := by
  have hd := (series_summable ha D_control 2 t).norm
  have hg := (series_summable ha G_control 2 t).norm
  have h (i : Index) : ‖iteratedDeriv 2 (D i) t * a i‖ + ‖iteratedDeriv 2 (G i) t * a i‖ ≤
      80290 * |a i| := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by unfold D G; linarith only [column_curvature (node i) (kind i) ht]) (abs_nonneg _)
  have h₁ := hasSum_le h (hd.hasSum.add hg.hasSum) (ha.mul_left 80290)
  rw [synthesis_iterated ha D_control, synthesis_iterated ha G_control, ← Real.norm_eq_abs,
    ← Real.norm_eq_abs]
  linarith only [h₁, norm_tsum_le_tsum_norm hd, norm_tsum_le_tsum_norm hg]

theorem signed_derivatives {f g : ℝ → ℝ} (hf : ∀ k : ℕ, ContDiff ℝ k f)
    (hg : ∀ k : ℕ, ContDiff ℝ k g) (σ : ℝ) (k : ℕ) :
    iteratedDeriv k (signed σ f g) = signed σ (iteratedDeriv k f) (iteratedDeriv k g) := by
  induction k with
  | zero => simp only [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ, iteratedDeriv_succ]
    have h₁ := (contDiff_nat_iff_iteratedDeriv.mp (hf (k+1))).2 k (by omega)
    have h₂ := (contDiff_nat_iff_iteratedDeriv.mp (hg (k+1))).2 k (by omega)
    exact funext fun t => ((h₁ t).hasDerivAt.add ((h₂ t).hasDerivAt.const_mul σ)).deriv

theorem combined_curvature (ha : HasSum (fun i => |a i|) K) {σ : ℝ} (hσ : |σ| = 1)
    {t : ℝ} (ht : 0 ≤ t) : |iteratedDeriv 2 (combined σ a) t| / 2 ≤ 40145*K := by
  rw [combined, signed_derivatives (synthesis_smooth ha D_control)
    (synthesis_smooth ha G_control), signed]
  refine le_trans (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)) ?_
  rw [abs_mul, hσ, one_mul]
  exact synthesis_curvature ha ht

end Interpolation
end
end TriangularVortexLattices.ExactCertificates
