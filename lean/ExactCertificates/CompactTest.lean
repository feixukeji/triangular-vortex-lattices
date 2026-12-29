import ExactCertificates.Contact
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Convergence of radial spectral statistics

The estimates below are uniform in the flux and magnetic periods. Twice
continuously differentiable compactly supported tests suffice.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open SQ SQ.Torus Vortex Filter
open scoped Real Topology
namespace Interpolation

theorem compact_cancel_sum {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    Summable (cancelNorm g) := by
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport g) from hg).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt R
  rw [← summable_nat_add_iff N]
  refine summable_zero.congr ?_
  intro k
  have hn : ((k+N : ℕ) : ℝ) ∉ tsupport g := by
    intro hh
    exact hN.not_ge ((show (N:ℝ) ≤ ((k+N:ℕ):ℝ) by exact_mod_cast Nat.le_add_left N k).trans (hR hh))
  rw [cancelNorm_eq, image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn]
  simp [jetNorm, nodeJet]

theorem summable_restored {g : ℝ → ℝ} (hc : Continuous g) (hg : HasCompactSupport g)
    {T : Torus} (u : State T) : Summable (fun k => restore g (sk T k) * q u k) := by
  obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support hg
  have hb := beta_pos
  apply summable_mul_q
  refine ((summable_G T (show 0 < 17/50 * beta by positivity)).mul_right C).of_norm_bounded ?_
  intro k
  rw [restore_vortex, norm_mul, Real.norm_of_nonneg (G_pos _ _).le]
  exact mul_le_mul_of_nonneg_left (hC _) (G_pos _ _).le

def normalizedTest (φ : ℝ → ℝ) (t : ℝ) := Real.exp (π*(17/50)*t) * φ t

theorem restore_test (φ : ℝ → ℝ) :
    restore (normalizedTest φ) = fun x => φ (beta*x) := by
  funext x
  rw [restore, normalizedTest, ← mul_assoc, ← Real.exp_add, Spectrum.h, neg_mul, neg_add_cancel,
    Real.exp_zero, one_mul]
  rfl

variable (I : FiniteInverse (-1))

include I in
theorem compact_test_bound (φ : ℝ → ℝ) (hs : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T : Torus} (u : State T),
      |deficit u (fun x => φ (beta*x))| ≤ c * nodeGap u := by
  let g := normalizedTest φ
  have h₁ : ContDiff ℝ 2 g := by unfold g normalizedTest; fun_prop
  have h₂ : HasCompactSupport g := HasCompactSupport.mul_left
    (f := fun t => Real.exp (π*(17/50)*t)) hc
  have h₃ : HasCompactSupport (iteratedDeriv 2 g) := by
    rw [show (2:ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact h₂.deriv.deriv
  obtain ⟨C,hC⟩ := (h₁.continuous_iteratedDeriv 2 (by norm_num)).bounded_above_of_compact_support h₃
  refine ⟨estimate g (max 1 C), estimate_pos g (lt_max_of_lt_left one_pos), ?_⟩
  intro T u
  rw [← restore_test]
  refine deficit_estimate I g h₁ (compact_cancel_sum h₂) ?_ (summable_restored h₁.continuous h₂) u
  intro t _
  rw [← Real.norm_eq_abs]
  exact (hC t).trans (le_max_right _ _)

include I in
theorem compact_test_tendsto {ι : Type*} {l : Filter ι} {T : ι → Torus}
    (u : ∀ i, State (T i)) (hu : Tendsto (fun i => nodeGap (u i)) l (𝓝 0))
    (φ : ℝ → ℝ) (hs : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun i => spectrum (u i) (fun x => φ (beta*x))) l
      (𝓝 (theta triTorus (fun x => φ (beta*x)))) := by
  obtain ⟨C,_,hC⟩ := compact_test_bound I φ hs hc
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa using hu.const_mul C)
  intro i
  rw [Real.dist_eq]
  exact hC (u i)

end Interpolation
end
end TriangularVortexLattices.ExactCertificates
