import Vortex.Gaussian
import ExactFourier.Triangle

/-!
# Scaled Gaussian lattice sums

The Poisson error at width σ on the reciprocal lattice scaled by 1/n is
the nonzero part of the dual theta sum multiplied by n²/σ. We prove both
uniform boundedness and decay. No estimates depend on a rectangular basis.
-/
open SQ SQ.Torus Filter Set
open scoped Real Topology
noncomputable section
namespace Vortex

set_option maxHeartbeats 400000

def scaledTheta (S : Torus) (n : ℕ) (P : ℝ → ℝ) :=
  ∑' k : Label, P (sk S k / (n : ℝ) ^ 2)

def gaussianError (S : Torus) (t : ℝ) := t * (theta S (G t) - 1)

theorem state_nonempty (S : Torus) : Nonempty (State S) := by
  have hz : QuasiPeriodic S.ω 0 := by
    exact fun k => ⟨1, by simp, by simp [magTrans]⟩
  obtain ⟨p,_⟩ := exists_phase (T := S) isLLL_zero hz
  obtain ⟨u,hu⟩ := exists_unit_sp_of_phase p
  exact ⟨⟨p,u,hu⟩⟩

theorem theta_inversion (S : Torus) (hS : S.N = 1) {t : ℝ} (ht : 0 < t) :
    theta S (G t) = t⁻¹ * theta S (G t⁻¹) := by
  obtain ⟨u⟩ := state_nonempty S
  simpa only [spectrum,theta,q_one_flux u hS,mul_one] using gaussian_duality u ht

lemma scale_G (n : ℕ) (σ x : ℝ) : G σ (x / (n : ℝ)^2) = G (σ / (n : ℝ)^2) x := by
  unfold G
  congr 1
  ring

lemma scaledTheta_G (S : Torus) (n : ℕ) (σ : ℝ) :
    scaledTheta S n (G σ) = theta S (G (σ / (n : ℝ)^2)) :=
  tsum_congr fun _ => scale_G _ _ _

lemma scaledTheta_error (S : Torus) (hS : S.N = 1) {n : ℕ} (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) :
    scaledTheta S n (G σ) - (n : ℝ)^2 / σ = gaussianError S ((n : ℝ)^2 / σ) := by
  rw [scaledTheta_G, theta_inversion S hS (by positivity), inv_div, gaussianError]
  ring

private theorem summable_inv_sq (S : Torus) :
    Summable (fun k : Label => 1 / (sk S k)^2) := by
  have h : Summable (fun k => 4 / (1 + sk S k)^2) :=
    summable_radial_ak (T := S) (f := fun x => 4 / (1 + x)^2)
      ⟨4,fun x hx => (abs_of_pos (by positivity)).le⟩
  apply Summable.of_norm_bounded_eventually h
  filter_upwards [(summable_G S one_pos).tendsto_cofinite_zero.eventually
    (gt_mem_nhds (G_pos 1 1))] with k hk
  have he : 1 < sk S k := by
    by_contra! hle
    have H : G 1 1 ≤ G 1 (sk S k) := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hle (by positivity)))
    exact not_lt.mpr H hk
  rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma theta_tail (S : Torus) {t : ℝ} (ht : 0 < t) :
    theta S (G t) - 1 = ∑' k : Label, if k = 0 then 0 else G t (sk S k) := by
  rw [theta, (summable_G S ht).tsum_eq_add_tsum_ite 0, sk_zero, G_zero, add_sub_cancel_left]

lemma one_le_theta (S : Torus) {t : ℝ} (ht : 0 < t) : 1 ≤ theta S (G t) := by
  simpa [theta] using (summable_G S ht).le_tsum 0 (fun k _ => (G_pos _ _).le)

lemma gaussianError_nonneg (S : Torus) {t : ℝ} (ht : 0 < t) : 0 ≤ gaussianError S t :=
  mul_nonneg ht.le (sub_nonneg.mpr (one_le_theta S ht))

theorem gaussianError_majorant (S : Torus) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → gaussianError S t ≤ C / t := by
  obtain ⟨c,hc⟩ := G_decay one_pos
  have hc₀ : 0 ≤ c := by
    have h := hc 0 le_rfl
    simp at h
    linarith
  let b := fun k : Label => 1 / (sk S k)^2
  refine ⟨c * ∑' k, b k, mul_nonneg hc₀ (tsum_nonneg fun k => by unfold b; positivity), ?_⟩
  intro t ht
  let d := fun k => if k = 0 then 0 else G t (sk S k)
  have hd : ∀ k, 0 ≤ d k := by
    intro k
    unfold d
    split
    · exact le_rfl
    · exact (G_pos _ _).le
  have he (k : Label) : d k ≤ c / t ^ 2 * b k := by
    unfold d b
    split
    · positivity
    next hk =>
      have hx := sk_pos S hk
      have h := hc (t * sk S k) (by positivity)
      rw [abs_of_pos (G_pos _ _), show G 1 (t * sk S k) = G t (sk S k) by
        unfold G; rw [mul_one, mul_assoc]] at h
      refine h.trans ?_
      rw [div_mul_div_comm, mul_one, ← mul_pow]
      exact div_le_div_of_nonneg_left hc₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 2)
  have hs := (summable_inv_sq S).mul_left (c / t ^ 2)
  have h := (Summable.of_nonneg_of_le hd he hs).tsum_le_tsum he hs
  rw [tsum_mul_left] at h
  rw [gaussianError, theta_tail S ht]
  exact (mul_le_mul_of_nonneg_left h ht.le).trans_eq (by unfold b; field_simp)

theorem gaussianError_tendsto (S : Torus) : Tendsto (gaussianError S) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := gaussianError_majorant S
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := C) tendsto_id) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact gaussianError_nonneg S ht
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact h t ht

theorem gaussianError_bounded (S : Torus) (hS : S.N = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → gaussianError S t ≤ C := by
  obtain ⟨C,hC,h⟩ := gaussianError_majorant S
  have h₁ := one_le_theta S one_pos
  refine ⟨C + theta S (G 1), by linarith, ?_⟩
  intro t ht
  rcases le_total 1 t with he | he
  · exact (h _ ht).trans ((div_le_self hC he).trans (by linarith))
  · have hi : 1 ≤ t⁻¹ := one_le_inv₀ ht |>.mpr he
    have hh : theta S (G t⁻¹) ≤ theta S (G 1) :=
      (summable_G S (inv_pos.mpr ht)).tsum_le_tsum (fun k => G_anti (sk_nonneg S k) hi)
        (summable_G S one_pos)
    rw [gaussianError, theta_inversion S hS ht, mul_sub, ← mul_assoc, mul_inv_cancel₀ ht.ne']
    linarith

lemma scale_tendsto {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / σ) atTop atTop :=
  ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const hσ

theorem scaledG_residual (S : Torus) (hS : S.N = 1) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n : ℕ => scaledTheta S n (G σ) - (n : ℝ)^2 / σ) atTop (𝓝 0) := by
  refine ((gaussianError_tendsto S).comp (scale_tendsto hσ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (scaledTheta_error S hS hn hσ).symm

theorem scaled_tail_zero (S : Torus) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 * ∑' k : Label, if k = 0 then 0
      else G (1/4) ((n : ℝ)^2 * sk S k)) atTop (𝓝 0) := by
  have h := ((gaussianError_tendsto S).comp (scale_tendsto (by norm_num : (0 : ℝ) < 4))).const_mul 4
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply, gaussianError]
  rw [theta_tail S (by positivity), ← mul_assoc, show 4 * ((n : ℝ)^2 / 4) = (n : ℝ)^2 by ring]
  apply congrArg (fun y : ℝ => (n : ℝ)^2 * y)
  refine tsum_congr fun k => ?_
  split
  · rfl
  · unfold G
    congr 1
    ring

end Vortex
