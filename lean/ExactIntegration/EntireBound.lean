import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An entire solution of P″ = −6P² vanishes

Maximize the product of the norm and the squared distance to the boundary
on a closed disk. Cauchy's estimate at that maximum yields a bound at
the center independent of the solution, decreasing as the inverse square
of the radius.
-/

noncomputable section
open Metric
namespace Vortex

variable {P : ℂ → ℂ}

private theorem maximum_bound {z x : ℂ} {R : ℝ}
    (hx : x ∈ closedBall z R) (hp : 0 < (R - dist x z)^2 * ‖P x‖)
    (hm : ∀ y ∈ closedBall z R, (R - dist y z)^2 * ‖P y‖ ≤ (R - dist x z)^2 * ‖P x‖)
    (hd : Differentiable ℂ P)
    (he : ∀ y, iteratedDeriv 2 P y = -6 * P y ^ 2) :
    (R - dist x z)^2 * ‖P x‖ ≤ 16 / 3 := by
  let r := (R - dist x z) / 2
  have hp' : 0 < ‖P x‖ := pos_of_mul_pos_right hp (sq_nonneg _)
  have hr : 0 < r := by
    have hle := mem_closedBall.mp hx
    have hlt : dist x z < R := hle.lt_of_ne (by intro h; rw [h,sub_self] at hp; simp at hp)
    exact half_pos (sub_pos.mpr hlt)
  have hb : ∀ y ∈ sphere x r, ‖P y‖ ≤ 4 * ‖P x‖ := by
    intro y hy
    have ht := dist_triangle y x z
    rw [mem_sphere.mp hy] at ht
    have hy' : r ≤ R - dist y z := by unfold r at *; linarith
    have hm' := hm y (mem_closedBall.mpr (by linarith))
    have hn := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hy' 2) (norm_nonneg (P y))
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
    refine (hn.trans hm').trans_eq ?_
    unfold r
    ring
  have hc : DiffContOnCl ℂ P (ball x r) := ⟨hd.differentiableOn,hd.continuous.continuousOn⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hc hb
  rw [he, norm_mul, norm_neg, norm_pow, le_div_iff₀ (by positivity)] at h
  norm_num [Nat.factorial, Complex.norm_ofNat] at h
  apply (mul_le_mul_iff_right₀ hp').mp
  unfold r at h
  linarith only [h]

theorem entire_quadratic_zero (hd : Differentiable ℂ P)
    (he : ∀ y, iteratedDeriv 2 P y = -6 * P y ^ 2) (z : ℂ) : P z = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let R := 1 + 6 / ‖P z‖
  have hR : 0 < R := by unfold R; positivity
  let f := fun x : ℂ => (R - dist x z)^2 * ‖P x‖
  have hf : Continuous f := by
    have hP := hd.continuous
    unfold f
    fun_prop
  have hz := mem_closedBall_self (x := z) hR.le
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall z R).exists_isMaxOn ⟨z,hz⟩ hf.continuousOn
  have hlo : R^2 * ‖P z‖ ≤ f x := by simpa [f] using hm hz
  have hhi := maximum_bound hx ((by positivity : 0 < R^2 * ‖P z‖).trans_le hlo)
    (fun _ hy => hm hy) hd he
  have hge : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hc : 6 < R * ‖P z‖ := by
    unfold R
    rw [add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  have ht := mul_le_mul_of_nonneg_right (show R ≤ R^2 by nlinarith) hp.le
  linarith only [hc, ht, hlo.trans hhi]

end Vortex
