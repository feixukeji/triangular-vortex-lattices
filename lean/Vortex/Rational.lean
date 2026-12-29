import ExactIntegration.Comparison
import Vortex.Gaussian
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The two rational profiles on the whole reciprocal lattice

The first moment eliminates the affine term in the rational identity.
The limiting profile at zero differs from contact at exactly one mode.
-/
noncomputable section
open SQ MeasureTheory Set Filter TriangularVortexLattices
open SQ.Torus (sk)
open TriangularVortexLattices.ExactCertificates
open scoped Real Topology
namespace Vortex

variable {T : Torus}

def profile (Y : ℝ → ℝ) (x : ℝ) := G 1 x * Y (beta*x)

private def major (u : State T) (k : Label) :=
  G 1 (sk T k) * q u k + beta * (sk T k * G 1 (sk T k) * q u k)

private theorem summable_major (u : State T) : Summable (major u) :=
  (summable_Gq u one_pos).add ((summable_mul_q u (summable_x_G T one_pos)).mul_left beta)

lemma profile_U_nonneg {c x : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hx : 0 ≤ x) :
    0 ≤ profile (U c) x :=
  mul_nonneg (G_pos _ _).le (U_bounds hc hc' (mul_nonneg beta_pos.le hx)).1

private lemma profile_U_le (u : State T) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (k : Label) :
    profile (U c) (sk T k) * q u k ≤ major u k := by
  have hx := mul_nonneg beta_pos.le (sk_nonneg T k)
  have h := (U_bounds hc hc' hx).2.trans
    (max_le (le_add_of_nonneg_right hx) (le_add_of_nonneg_left zero_le_one))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (G_pos 1 _).le)
    (q_bounds u k).1).trans_eq (by unfold major; ring)

theorem summable_profile_U (u : State T) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    Summable (fun k => profile (U c) (sk T k) * q u k) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (profile_U_nonneg hc hc' (sk_nonneg T k)) (q_bounds u k).1)
    (profile_U_le u hc hc') (summable_major u)

private theorem profile_W_series (u : State T) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    HasSum (fun k => c * (1-c) * (profile (W c) (sk T k) * q u k))
      (C v c * spectrum u (G 1) - spectrum u (profile (U c))) := by
  have ht : HasSum (fun k => beta * sk T k * G 1 (sk T k) * q u k)
      (v * spectrum u (G 1)) := by
    rw [show v = beta / (2 * π) from rfl, ← t_identity]
    apply Summable.hasSum
    simpa only [mul_assoc] using
      (summable_mul_q u (summable_x_G T one_pos)).mul_left beta
  have h₀ := (summable_Gq u one_pos).hasSum
  have he := (h₀.mul_left v).sub ht
  change HasSum _ (v * spectrum u (G 1) - v * spectrum u (G 1)) at he
  rw [sub_self] at he
  have hs := ((h₀.mul_left (C v c)).sub (summable_profile_U u hc hc'.le).hasSum).sub (he.mul_left c)
  rw [mul_zero, sub_zero] at hs
  refine hs.congr_fun fun k => ?_
  have h := C_sub_U v (D_pos hc hc'.le (mul_nonneg beta_pos.le (sk_nonneg T k))).ne'
  unfold profile
  linear_combination -G 1 (sk T k) * q u k * h

theorem summable_profile_W (u : State T) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Summable (fun k => profile (W c) (sk T k) * q u k) := by
  have hp := (mul_pos hc (sub_pos.mpr hc')).ne'
  exact ((profile_W_series u hc hc').summable.mul_left (c * (1-c))⁻¹).congr
    fun _ => inv_mul_cancel_left₀ hp _

theorem profile_identity (u : State T) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    c * (1-c) * spectrum u (profile (W c)) =
      C v c * spectrum u (G 1) - spectrum u (profile (U c)) := by
  rw [spectrum, ← tsum_mul_left]
  exact (profile_W_series u hc hc').tsum_eq

/-- As c decreases to zero, U tends to one away from the origin.
The zero Fourier mode contributes the missing one. -/
theorem profile_U_tendsto (u : State T) :
    Tendsto (fun c => spectrum u (profile (U c))) (𝓝[>] (0 : ℝ))
      (𝓝 (spectrum u (G 1) - 1)) := by
  have he : spectrum u (G 1) - 1 =
      ∑' k : Label, if k = 0 then 0 else G 1 (sk T k) * q u k := by
    rw [spectrum, (summable_Gq u one_pos).tsum_eq_add_tsum_ite 0]
    simp
  rw [he]
  apply tendsto_tsum_of_dominated_convergence (f := fun c k => profile (U c) (sk T k) * q u k)
    (summable_major u)
  · intro k
    by_cases hk : k = 0
    · simp [hk,profile]
    rw [if_neg hk]
    have hx := mul_pos beta_pos (sk_pos T hk)
    have hd : ContinuousAt (fun c => U c (beta * sk T k)) 0 := by
      have hd₁ : ContinuousAt (fun c => D c (beta * sk T k)) 0 := by unfold D; fun_prop
      have hd₂ : D 0 (beta * sk T k) ≠ 0 := by simpa [D] using hx.ne'
      exact (continuousAt_const (y := beta * sk T k)).div hd₁ hd₂
    have ht := (tendsto_const_nhds (x := G 1 (sk T k)) |>.mul
      (hd.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))).mul_const (q u k)
    have hu : U 0 (beta * sk T k) = 1 := by simp [U,D,hx.ne']
    rw [hu,mul_one] at ht
    exact ht
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with c hc k
    rw [Real.norm_of_nonneg (mul_nonneg
      (profile_U_nonneg hc.1 hc.2.le (sk_nonneg T k)) (q_bounds u k).1)]
    exact profile_U_le u hc.1 hc.2.le k

end Vortex
