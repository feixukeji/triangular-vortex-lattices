import ExactFourier.CellWaves
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Random-origin mean square of a filtered density

The density has an absolutely convergent series on the whole plane, so
integrating an L¹ kernel against it multiplies coefficients. Compact support
of the multiplier leaves finitely many lattice sites on each individual cell.
-/

open SQ SQ.Torus MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology Classical InnerProductSpace FourierTransform SchwartzMap ContDiff

namespace Vortex
noncomputable section

set_option maxHeartbeats 650000

variable {T : Torus}

lemma fourier_at_freq (T : Torus) (k : Label) (g : ℂ → ℂ) :
    𝓕 g (freq T k) = ∫ z, mode (T.ak k) z * g z := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have he : ⟪z, freq T k⟫_ℝ = -crs (T.ak k) z := by
    rw [real_inner_comm, Complex.inner, mul_comm]
    exact dot_freq k z
  simp only [he,smul_eq_mul,mode]
  congr 2
  push_cast
  ring

/-- Convolution evaluated at the origin of the field f. -/
def densityFilter (g f : ℂ → ℂ) := ∫ z : ℂ, g z * ((‖f (-z)‖ ^ 2 : ℝ) : ℂ)

theorem densityFilter_series (u : State T) {g : ℂ → ℂ} (hg : Integrable g)
    (p : ℝ × ℝ) : HasSum (fun k => (rhoHat u k * 𝓕 g (freq T k)) *
      cellWave T k (originPoint T p)) (densityFilter g (originField u p)) := by
  let x := originPoint T p
  let c k := rhoHat u k * cellWave T k x
  let F (k : Label) (z : ℂ) := c k * (mode (T.ak k) z * g z)
  have hi (k) : Integrable (F k) := by
    apply Integrable.const_mul
    apply hg.bdd_mul (show Continuous (mode (T.ak k)) by unfold mode crs; fun_prop).aestronglyMeasurable
    exact Eventually.of_forall fun z => (norm_mode _ z).le
  have hn (k) (z) : ‖F k z‖ = ‖rhoHat u k‖ * ‖g z‖ := by
    simp only [F,c,norm_mul,cellWave_norm,norm_mode,one_mul,mul_one]
  have hs : Summable fun k => ∫ z, ‖F k z‖ := by
    simp_rw [hn,integral_const_mul]
    exact (summable_rhoHat u).mul_right _
  have he (z : ℂ) : ∑' k, F k z = g z * ((‖originField u p (-z)‖ ^ 2 : ℝ) : ℂ) := by
    rw [originField_density,neg_add_eq_sub]
    apply HasSum.tsum_eq
    refine ((density_series u (x-z)).mul_left (g z)).congr_fun fun k => ?_
    unfold F c
    rw [cellWave_sub]
    ring
  have h := hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [he] at h
  refine h.congr_fun (fun k => ?_)
  unfold F c x
  rw [integral_const_mul, fourier_at_freq]
  ring

lemma finite_lattice_support (T : Torus) {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    ∃ s : Finset Label, ∀ k ∉ s, f (freq T k) = 0 := by
  obtain ⟨R,hR⟩ := hf.isCompact.isBounded.exists_norm_le
  have he : ∀ᶠ k in cofinite, G 1 (sk T k) < G 1 (R^2) :=
    (summable_G T one_pos).tendsto_cofinite_zero.eventually (gt_mem_nhds (G_pos _ _))
  refine ⟨(eventually_cofinite.mp he).toFinset, fun k hk => ?_⟩
  by_contra hn
  have hb := hR _ (subset_tsupport f (show freq T k ∈ Function.support f from hn))
  rw [freq_norm] at hb
  apply hk
  rw [Set.Finite.mem_toFinset]
  apply not_lt.mpr
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) (by positivity)

/-- The formula uses the ordinary Fourier transform on the real plane ℂ. -/
theorem densityFilter_mean_square (u : State T) {g : ℂ → ℂ} (hg : Integrable g)
    (hc : HasCompactSupport (𝓕 g)) :
    HasSum (fun k => ‖𝓕 g (freq T k)‖ ^ 2 * G 1 (sk T k) * q u k)
      (∫ p, ‖densityFilter g (originField u p)‖ ^ 2 ∂mu01) := by
  obtain ⟨s,hs⟩ := finite_lattice_support T hc
  let c k := rhoHat u k * 𝓕 g (freq T k)
  have he (p) : densityFilter g (originField u p) =
      ∑ k ∈ s, c k * cellWave T k (originPoint T p) := by
    refine (densityFilter_series u hg p).unique (hasSum_sum_of_ne_finset_zero ?_)
    intro k hk
    simp [hs k hk]
  simp_rw [he]
  rw [finite_cell_parseval]
  have heq (k) : ‖c k‖ ^ 2 = ‖𝓕 g (freq T k)‖ ^ 2 * G 1 (sk T k) * q u k := by
    unfold c
    rw [norm_mul,mul_pow,density_power]
    ring
  simp_rw [heq]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  simp [hs k hk]

theorem testKernel_integrable {f : ℂ → ℂ}
    (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) : Integrable (𝓕⁻ f) := by
  let φ : 𝓢(ℂ,ℂ) := hc.toSchwartzMap hd
  change Integrable (𝓕⁻ (φ : ℂ → ℂ))
  rw [← SchwartzMap.fourierInv_coe]
  exact SchwartzMap.integrable (𝓕⁻ φ : 𝓢(ℂ,ℂ))

theorem densityFilter_inverse (u : State T) {f : ℂ → ℂ}
    (hc : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) :
    HasSum (fun k => ‖f (freq T k)‖ ^ 2 * G 1 (sk T k) * q u k)
      (∫ p, ‖densityFilter (𝓕⁻ f) (originField u p)‖ ^ 2 ∂mu01) := by
  let φ := hc.toSchwartzMap hd
  have hi := testKernel_integrable hc hd
  have he : 𝓕 (𝓕⁻ f) = f := by
    change 𝓕 (𝓕⁻ (φ : ℂ → ℂ)) = (φ : ℂ → ℂ)
    rw [← SchwartzMap.fourierInv_coe,← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  simpa only [he] using densityFilter_mean_square u hi (by rw [he];exact hc)

end
end Vortex
