import ExactIntegration.SquareRelative
import ExactIntegration.Thickness

/-!
# The rational profile for the scattering-length comparison

The triangle's nonzero shell indices are at least one. On the square,
the upper bound for a secant of U is the second moment minus the first
moment. Our convergent shell bounds make this difference strictly negative.
-/

noncomputable section

open SQ Real Set Filter MeasureTheory
open SQ.Torus (sk)
open scoped Topology
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates

namespace Vortex

open SquareBounds SquareBounds.Shape

private theorem scaled_moment_lt :
    theta squareTorus (fun x => (beta*x)^2 * G 1 x) <
    theta squareTorus (fun x => beta*x * G 1 x) := by
  have h₁ := (envelope square (base_le square) (fun t => t)
    (fun n hn => by
      have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
      rw [scale]
      nlinarith [beta_enclosure.2]) (fun _ h => h)).2.1
  have h₂ := (envelope square (base_le square) (fun t => t^2)
    (fun n _ => by
      rw [scale]
      exact pow_le_pow_left₀ (mul_nonneg beta_pos.le (Nat.cast_nonneg _))
        (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [beta_enclosure.2])) _)
    (fun _ _ => sq_nonneg _)).2.2
  have hb := beta_pos
  have hq := base_pos square
  rw [head_square,cell] at h₁ h₂
  let f := fun (b q : ℝ) => 4*(b*q) + 4*(b*2*q^2) + 4*(b*4*q^4) + 8*(b*5*q^5)
  let g := fun (b q : ℝ) => 4*(b^2*q) + 4*((b*2)^2*q^2) + 4*((b*4)^2*q^4) +
    8*((b*5)^2*q^5) + 0.0000035
  have hf : f 0.8660254 0.0432139 ≤ f beta (base square) := by
    have := beta_enclosure.1
    have := square_base.1
    unfold f
    gcongr
  have hg : g beta (base square) ≤ g 0.8660255 0.043214 := by
    have := beta_enclosure.2
    have := square_base.2
    unfold g
    gcongr
  have hh : g 0.8660255 0.043214 < f 0.8660254 0.0432139 := by norm_num [f,g]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at h₁ h₂
  exact lt_of_le_of_lt h₂ (lt_of_le_of_lt hg (hh.trans_le (hf.trans h₁)))

private theorem U_secant {x y t : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1)
    (ht : 0 ≤ t) :
    U y t - U x t = (y-x) * (t^2 - t) / (D y t * D x t) := by
  have hd := D_pos (hx.trans hxy) hy ht
  have hd' := D_pos hx (hxy.le.trans hy) ht
  unfold U
  field_simp
  unfold D
  ring

private theorem U_secant_bound {x y t : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1)
    (ht : 0 ≤ t) :
    U y t - U x t ≤ (y-x) * (t^2 - t) := by
  have hd := D_pos (hx.trans hxy) hy ht
  have hd' := D_pos hx (hxy.le.trans hy) ht
  rw [U_secant hx hxy hy ht,div_le_iff₀ (mul_pos hd hd')]
  rcases le_total t 1 with h | h
  · have he : D y t * D x t ≤ 1 :=
      (mul_le_of_le_one_left hd'.le (show D y t ≤ 1 by unfold D; nlinarith)).trans
        (by unfold D; nlinarith)
    exact le_mul_of_le_one_right (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hxy.le) (by nlinarith)) he
  · have he : 1 ≤ D y t * D x t :=
      one_le_mul_of_one_le_of_one_le (by unfold D; nlinarith) (by unfold D; nlinarith)
    exact le_mul_of_one_le_right (mul_nonneg (sub_nonneg.mpr hxy.le) (by nlinarith)) he

theorem summable_U_theta (T : Torus) (hT : T.N = 1) {u : ℝ} (hu : u ∈ Ioc 0 1) :
    Summable (fun k => profile (U u) (sk T k)) := by
  obtain ⟨w⟩ := state_nonempty T
  simpa only [q_one_flux w hT,mul_one] using summable_profile_U w hu.1 hu.2

theorem square_U_strictAnti : StrictAntiOn (fun u => theta squareTorus (profile (U u))) (Ioc 0 1) := by
  intro x hx y hy hxy
  have h₁ := (summable_x_G squareTorus one_pos).mul_left beta
  have h₂ := (summable_pow_G squareTorus one_pos 2).mul_left (beta^2)
  simp only [← mul_assoc] at h₁ h₂
  have hs : Summable (fun k => (beta * sk squareTorus k)^2 * G 1 (sk squareTorus k)) := by
    simp only [mul_pow]; exact h₂
  have h := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (sub_neg.mpr scaled_moment_lt)
  unfold theta at *
  rw [← sub_neg, ← (summable_U_theta _ squareTorus_N hy).tsum_sub (summable_U_theta _ squareTorus_N hx)]
  rw [← hs.tsum_sub h₁, ← tsum_mul_left] at h
  refine lt_of_le_of_lt (Summable.tsum_le_tsum ?_
    ((summable_U_theta _ squareTorus_N hy).sub (summable_U_theta _ squareTorus_N hx))
    ((hs.sub h₁).mul_left (y-x))) h
  intro k
  have hu := U_secant_bound hx.1 hxy hy.2 (mul_nonneg beta_pos.le (sk_nonneg squareTorus k))
  unfold profile
  convert mul_le_mul_of_nonneg_left hu (G_pos 1 (sk squareTorus k)).le using 1 <;> ring

theorem triangle_U_mono : MonotoneOn (fun u => theta triTorus (profile (U u))) (Ioc 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  apply (summable_U_theta _ triTorus_N hx).tsum_le_tsum _ (summable_U_theta _ triTorus_N hy)
  intro k
  unfold profile
  apply mul_le_mul_of_nonneg_left _ (G_pos _ _).le
  have h : beta * sk triTorus k = shell k := by
    simpa only [cell,scale,one_mul,site,index,shell] using site_scale triangle k
  rw [h,← sub_nonneg,U_secant hx.1 hxy hy.2 (by positivity)]
  have he : (0:ℝ) ≤ (shell k:ℝ)^2 - shell k := by
    rw [sub_nonneg]
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (shell k)
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxy.le) he)
    (mul_pos (D_pos hy.1 hy.2 (by positivity)) (D_pos hx.1 hx.2 (by positivity))).le

theorem HΔ_strictAnti : StrictAntiOn HΔ (Ioc 0 1) := by
  intro x hx y hy hxy
  apply div_lt_div_of_pos_right _ (Δθ_pos le_rfl)
  change Δ (profile (U y)) < Δ (profile (U x))
  have hs : theta squareTorus (profile (U y)) < theta squareTorus (profile (U x)) :=
    square_U_strictAnti hx hy hxy
  have ht : theta triTorus (profile (U x)) ≤ theta triTorus (profile (U y)) :=
    triangle_U_mono hx hy hxy.le
  unfold Δ
  linarith

private theorem theta_profile_U_continuous (T : Torus) :
    ContinuousOn (fun u => theta T (profile (U u))) (Ioc 0 1) := by
  intro u hu
  apply tendsto_tsum_of_dominated_convergence
    (f := fun t k => profile (U t) (sk T k)) (g := fun k => profile (U u) (sk T k))
    ((summable_G T one_pos).add ((summable_x_G T one_pos).mul_left beta))
  · intro k
    have h : ContinuousAt (fun t => profile (U t) (sk T k)) u := by
      have hd : ContinuousAt (fun t => D t (beta * sk T k)) u := by unfold D; fun_prop
      unfold profile U
      exact continuousAt_const.mul (continuousAt_const.div hd
        (D_pos hu.1 hu.2 (mul_nonneg beta_pos.le (sk_nonneg _ _))).ne')
    exact h.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with t ht k
    have hx := sk_nonneg T k
    have hy := mul_nonneg beta_pos.le hx
    have hh := (U_bounds ht.1 ht.2 hy).2.trans
      (max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left zero_le_one))
    rw [Real.norm_of_nonneg (profile_U_nonneg ht.1 ht.2 hx)]
    exact (mul_le_mul_of_nonneg_left hh (G_pos 1 _).le).trans_eq (by ring)

theorem HΔ_continuous : ContinuousOn HΔ (Ioc 0 1) :=
  ((theta_profile_U_continuous squareTorus).sub
    (theta_profile_U_continuous triTorus)).div_const _

theorem HΔ_tendsto_zero_right : Tendsto HΔ (𝓝[>] 0) (𝓝 1) := by
  have he (T : Torus) (hT : T.N = 1) :
      Tendsto (fun u => theta T (profile (U u))) (𝓝[>] 0) (𝓝 (theta T (G 1) - 1)) := by
    obtain ⟨w⟩ := state_nonempty T
    simpa only [spectrum,theta,q_one_flux w hT,mul_one] using profile_U_tendsto w
  have h := ((he squareTorus squareTorus_N).sub (he triTorus triTorus_N)).div_const (Δθ 1)
  rw [sub_sub_sub_cancel_right,show theta squareTorus (G 1) - theta triTorus (G 1) =
    Δθ 1 from rfl,div_self (Δθ_pos le_rfl).ne'] at h
  exact h

theorem HΔ_one : HΔ 1 = v := by
  have ht (T : Torus) (hT : T.N = 1) : theta T (profile (U 1)) = v * theta T (G 1) := by
    obtain ⟨w⟩ := state_nonempty T
    have he := t_identity w beta
    simp only [spectrum,q_one_flux w hT,mul_one] at he
    rw [v,theta,theta,← he]
    apply tsum_congr
    intro k
    simp [profile,U,D,mul_comm]
  rw [HΔ,Δ,ht squareTorus squareTorus_N,ht triTorus triTorus_N, ← mul_sub]
  exact mul_div_cancel_right₀ _ (Δθ_pos le_rfl).ne'

theorem HΔ_pos {u : ℝ} (hu : u ∈ Ioc 0 1) : 0 < HΔ u := by
  exact lt_of_lt_of_le (HΔ_one.symm ▸ v_pos : 0 < HΔ 1)
    (HΔ_strictAnti.antitoneOn hu (right_mem_Ioc.mpr one_pos) hu.2)

theorem HΔ_le_one {u : ℝ} (hu : u ∈ Ioc 0 1) : HΔ u ≤ 1 := by
  apply ge_of_tendsto HΔ_tendsto_zero_right
  filter_upwards [Ioo_mem_nhdsGT hu.1] with y hy
  exact (HΔ_strictAnti ⟨hy.1,hy.2.le.trans hu.2⟩ hu hy.2).le

end Vortex
