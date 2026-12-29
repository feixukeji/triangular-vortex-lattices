import ExactFourier.Convolution
import Vortex.Weights

/-! # The random-origin shell equation in mean square -/

open SQ SQ.Torus MeasureTheory Filter TriangularVortexLattices.ExactCertificates
open scoped Real ComplexConjugate Topology FourierTransform ContDiff

namespace Vortex
noncomputable section

set_option maxHeartbeats 1300000

/-- The multiplier in the plane classification, in the paper's Fourier convention. -/
def shellMultiplier (ξ : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * (↑(beta * ‖ξ‖ ^ 2) : ℂ)) - 1

@[simp] lemma shellMultiplier_zero : shellMultiplier 0 = 0 := by simp [shellMultiplier]

lemma shellMultiplier_smooth : ContDiff ℝ ∞ shellMultiplier := by
  have hr : ContDiff ℝ ∞ (fun ξ : ℂ => beta * ‖ξ‖ ^ 2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hr)).cexp.sub contDiff_const

theorem shellMultiplier_bound (ξ : ℂ) :
    ‖shellMultiplier ξ‖ ≤ 2 * π * integerDist nodes (beta * ‖ξ‖ ^ 2) := by
  let t := beta * ‖ξ‖ ^ 2
  obtain ⟨n,_,he⟩ := integerDist_attained (X := nodes) ⟨1,one_mem_nodes⟩ t
  have hh : shellMultiplier ξ = Complex.exp (2 * π * Complex.I * ((t-n : ℝ) : ℂ)) - 1 := by
    rw [Complex.ofReal_sub, Complex.ofReal_intCast, mul_sub,
      mul_comm _ (n : ℂ),Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]
    rfl
  rw [hh,he]
  exact wave_bound _

theorem shellMultiplier_weight {ψ : ℂ → ℂ} {C : ℝ} (hC : ∀ ξ, ‖ψ ξ‖ ≤ C)
    (ξ : ℂ) : ‖(shellMultiplier * ψ) ξ‖ ^ 2 * G 1 (‖ξ‖ ^ 2) ≤
      (2 * π * C)^2 * nodeWeight (‖ξ‖ ^ 2) := by
  by_cases h : ξ = 0
  · simp [h]
  have hβ : (17/50) * beta ≤ 1 := by
    have he : beta ^ 2 = 3/4 := triBeta_sq
    nlinarith [sq_nonneg (beta - 1)]
  have hn : ‖(shellMultiplier * ψ) ξ‖ ≤ 2 * π * integerDist nodes (beta * ‖ξ‖ ^ 2) * C := by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (shellMultiplier_bound ξ) (hC ξ) (norm_nonneg _)
      ((norm_nonneg _).trans (shellMultiplier_bound ξ))
  rw [nodeWeight,ite_eq_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn 2)
    (G_anti (sq_nonneg _) hβ) (G_pos _ _).le (sq_nonneg _)).trans_eq ?_
  ring

variable {T : Torus} {ψ : ℂ → ℂ}

theorem shellFilter_mean_square (u : State T) (hc : HasCompactSupport ψ)
    (hd : ContDiff ℝ ∞ ψ) :
    HasSum (fun k => ‖shellMultiplier (freq T k) * ψ (freq T k)‖ ^ 2 * G 1 (sk T k) * q u k)
      (∫ p, ‖densityFilter (𝓕⁻ (shellMultiplier * ψ)) (originField u p)‖ ^ 2 ∂mu01) :=
  densityFilter_inverse (f := shellMultiplier * ψ) u hc.mul_left (shellMultiplier_smooth.mul hd)

theorem shellFilter_le_nodeGap (u : State T) (hc : HasCompactSupport ψ)
    (hd : ContDiff ℝ ∞ ψ) {C : ℝ} (hC : ∀ ξ, ‖ψ ξ‖ ≤ C) :
    (∫ p, ‖densityFilter (𝓕⁻ (shellMultiplier * ψ)) (originField u p)‖ ^ 2 ∂mu01) ≤
      (2 * π * C)^2 * nodeGap u := by
  apply hasSum_le _ (shellFilter_mean_square u hc hd)
    ((summable_mul_q u (summable_nodeWeight T)).hasSum.mul_left _)
  intro k
  have he := shellMultiplier_weight hC (freq T k)
  rw [Pi.mul_apply,freq_norm] at he
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (q_bounds u k).1

/-- At a uniformly random cell point, the filtered density tends to zero
in mean square even when every period lattice in the sequence differs. -/
theorem shellFilter_tendsto {S : ℕ → Torus} (u : ∀ n, State (S n))
    (h : Tendsto (fun n => nodeGap (u n)) atTop (𝓝 0))
    (hc : HasCompactSupport ψ) (hd : ContDiff ℝ ∞ ψ) :
    Tendsto (fun n => ∫ p, ‖densityFilter (𝓕⁻ (shellMultiplier * ψ)) (originField (u n) p)‖ ^ 2 ∂mu01)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd.continuous
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => (2 * π * C)^2 * nodeGap (u n)) atTop (𝓝 0) by
      simpa using h.const_mul ((2 * π * C)^2)) (fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
  exact fun n => shellFilter_le_nodeGap (u n) hc hd hC

end
end Vortex
