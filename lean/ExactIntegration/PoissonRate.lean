import Vortex.Residual

/-!
# A quantitative Poisson remainder for the dipolar energy

A bound uniform in the Gaussian width controls the part far from zero.
The inverse-width bound applied at the three widths in the variation
estimate controls the singular end. After u = L²v both contributions
are bounded by a constant times the zero-thickness collapse kernel.
This gives an absolute O(1/L) remainder, uniform in the thickness.
-/

noncomputable section
open SQ SQ.Torus MeasureTheory Set Filter Asymptotics
open TriangularVortexLattices.ExactEnergy
open scoped Real Topology
namespace Vortex
set_option maxHeartbeats 550000

private theorem gaussianError_variation_local (S : Torus) {D : ℝ} (hD : 0 < D)
    (hd : ∀ t, 0 < t → gaussianError S t ≤ D/t)
    {s t p : ℝ} (hs : 0 < s) (ht : 0 < t) (hp : 0 ≤ p) (he : s = (1-p)*t) :
    |gaussianError S t - gaussianError S s| ≤ 8 * (2*D/s) * p := by
  have hst : s ≤ t := by nlinarith
  have hm : theta S (G t) ≤ theta S (G s) :=
    (summable_G S ht).tsum_le_tsum (fun k => G_anti (sk_nonneg S k) hst) (summable_G S hs)
  have hb (x : ℝ) (hx : s/2 ≤ x) : gaussianError S x ≤ 2*D/s := by
    have hv := half_pos hs
    exact (hd x (hv.trans_le hx)).trans
      ((div_le_div_of_nonneg_left hD.le hv hx).trans_eq (by ring))
  exact scaled_difference_control (Z := theta S (G (s / 2)) - 1) ht hs he hp (by positivity)
    (gaussianError_nonneg S hs) (gaussianError_nonneg S ht) (sub_le_sub_right hm 1)
    (hb s (by linarith)) (hb t (by linarith)) (hb _ le_rfl)
    (by simpa using scaled_difference S hs hst)

theorem scaled_two_scales (E : ℝ → ℝ) {C D : ℝ}
    (h₁ : ∀ {s t p : ℝ}, 0 < s → 0 < t → 0 ≤ p → s = (1-p)*t →
      |E t - E s| ≤ 8*C*p)
    (h₂ : ∀ {s t p : ℝ}, 0 < s → 0 < t → 0 ≤ p → s = (1-p)*t →
      |E t - E s| ≤ 8*(2*D/s)*p)
    (hC : 0 < C) {N v : ℝ} (hN : 0 < N) (hv : 0 < v) :
    |E (N/2) - E (N/(2+N*v/π))| ≤
      (8*C+32*D) * (v/(2*π+v)) := by
  let s := N/(2+N*v/π)
  let p := N*v/(2*π+N*v)
  have hs : 0 < s := by unfold s; positivity
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
  have he : s = (1-p)*(N/2) := by
    unfold s p
    field_simp
    ring
  let e := |E (N/2) - E s|
  have h₁ : e ≤ 8*C :=
    (h₁ hs (half_pos hN) hp he).trans
      (mul_le_of_le_one_right (by positivity) hp')
  have h₂ : e * (2*π) ≤ 32*D*v := by
    have h := h₂ hs (half_pos hN) hp he
    refine (mul_le_mul_of_nonneg_right h Real.two_pi_pos.le).trans_eq ?_
    unfold s p
    field_simp
    ring
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_add, add_mul, add_comm (8*C*v)]
  exact add_le_add h₂ (mul_le_mul_of_nonneg_right h₁ hv.le)

theorem density_scale (a : ℝ) {L v : ℝ} (hL : 0 < L) (hv : 0 < v) :
    nuDensity a (L^2*v) ≤ nuDensity 0 v / L^3 := by
  have hs : √v * L ≤ √(a^2+L^2*v) := by
    calc
      _ = √(L^2*v) := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le, mul_comm]
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))
  rw [nuDensity, nuDensity, zero_pow (by decide : 2 ≠ 0), zero_add,
    div_div, mul_assoc (2*√π), ← mul_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 3) (by positivity))

private theorem errorMix_rescaled (S : Torus) (hS : S.N = 1) {C D : ℝ}
    (hC : 0 < C) (hD : 0 < D)
    (hc : ∀ t, 0 < t → gaussianError S t ≤ C)
    (hd : ∀ t, 0 < t → gaussianError S t ≤ D/t)
    (a : ℝ) {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 < v) :
    ‖errorMix S a n ((n:ℝ)^2*v)‖ ≤ ((8*C+32*D) / (n:ℝ)^3) * collapseKernel 0 v := by
  have hL : (0:ℝ) < n := by exact_mod_cast hn
  rw [errorMix_eq S hS a hn (by positivity), norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (by unfold nuDensity; positivity)]
  refine (mul_le_mul (scaled_two_scales (gaussianError S)
    (gaussianError_variation S hC hc) (gaussianError_variation_local S hD hd)
    hC (sq_pos_of_pos hL) hv)
    (density_scale a hL hv) (by unfold nuDensity; positivity) (by positivity)).trans_eq ?_
  rw [collapseKernel]
  ring

/-- The absolute remainder in the dipolar theta sum is O(1/n), with one
constant valid simultaneously for every nonnegative thickness. -/
theorem scaledFG_bound (S : Torus) (hS : S.N = 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {a : ℝ}, 0 ≤ a → ∀ {n : ℕ}, 0 < n →
      |scaledTheta S n (fun x => F a (Real.sqrt x) * G 2 x) -
        (n:ℝ)^2/2 * collapseIntegral a| ≤ A/(n:ℝ) := by
  obtain ⟨C,hC,hc⟩ := gaussianError_bounded S hS
  obtain ⟨D,hD,hd⟩ := gaussianError_majorant S
  have hd' (t : ℝ) (ht : 0 < t) : gaussianError S t ≤ (D+1)/t :=
    (hd _ ht).trans (div_le_div_of_nonneg_right (by linarith) ht.le)
  have h₀ := collapseIntegral_pos 0
  refine ⟨(8*C+32*(D+1))*collapseIntegral 0, by positivity, ?_⟩
  intro a ha n hn
  have hL : (0:ℝ) < n := by exact_mod_cast hn
  have he := integral_comp_mul_left_Ioi' (errorMix S a n) 0 (sq_pos_of_pos hL)
  rw [mul_zero,smul_eq_mul] at he
  rw [← (errorMix_identity S hS ha hn).2, ← he, abs_mul, abs_of_nonneg (sq_nonneg _),
    ← Real.norm_eq_abs]
  have hi : ‖∫ v in Ioi (0:ℝ), errorMix S a n ((n:ℝ)^2*v)‖ ≤
      ∫ v in Ioi (0:ℝ), ((8*C+32*(D+1))/(n:ℝ)^3) * collapseKernel 0 v := by
    refine norm_integral_le_of_norm_le ((collapseKernel_integrable 0).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact errorMix_rescaled S hS hC (show 0 < D+1 by linarith) hc hd' a hn hv
  refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq ?_
  rw [integral_const_mul, collapseIntegral]
  field_simp

private theorem trialTail_bound (S : Torus) {D : ℝ}
    (hd : ∀ t, 0 < t → gaussianError S t ≤ D/t) {n : ℕ} (hn : 0 < n) :
    0 ≤ trialTail S n ∧ trialTail S n ≤ 16*D / (n:ℝ)^4 := by
  have hL : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < (n:ℝ)^2/4 := by positivity
  have he : trialTail S n = theta S (G ((n:ℝ)^2 / 4)) - 1 := by
    rw [theta_tail S ht]
    refine tsum_congr fun k => ?_
    split
    · rfl
    · unfold G
      congr 1
      ring
  rw [he]
  refine ⟨sub_nonneg.mpr (one_le_theta S ht),?_⟩
  apply le_of_mul_le_mul_left _ ht
  exact (hd _ ht).trans_eq (by field_simp; ring)

private theorem scaledG_quarter_bound (S : Torus) (hS : S.N = 1) {C : ℝ} (hC : 0 < C)
    (hc : ∀ t, 0 < t → gaussianError S t ≤ C) {n : ℕ} (hn : 0 < n) :
    scaledTheta S n (G (1/4)) ≤ (4+C)*(n:ℝ)^2 := by
  have hm : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht := scaledTheta_error S hS hn (by norm_num : (0:ℝ) < 1/4)
  have h := ht.trans_le (hc _ (by positivity))
  have h' := le_mul_of_one_le_right hC.le (one_le_pow₀ hm (n := 2))
  linarith

/-- The coherent-state correction to the ideal theta sums is O(1/n²). -/
theorem trialSequence_error_bound {S : Torus} (hS : S.N = 1) (b : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ n : ℕ in atTop, ∀ {a : ℝ}, 0 ≤ a →
      |energy a b (trialSequence hS n).2 -
        (scaledTheta S n (G 2) - b * scaledTheta S n (fun x => F a (Real.sqrt x) * G 2 x))| ≤
        E/(n:ℝ)^2 := by
  obtain ⟨C,hC,hc⟩ := gaussianError_bounded S hS
  obtain ⟨D,hD,hd⟩ := gaussianError_majorant S
  have hb : 0 ≤ trialConstant b := by unfold trialConstant; positivity
  refine ⟨trialConstant b * (16*D*(4+C)), by positivity, ?_⟩
  filter_upwards [trialSequence_good S] with n hn
  intro a ha
  let T := largeCell hS n hn.1
  let p := (state_nonempty T).some.phase
  have h : coherentTail T < 1/2 := by rw [largeCell_coherentTail]; exact hn.2
  have he := coherentState_energy_error p h ha b
  rw [trialEnergy, largeCell_theta, largeCell_theta, largeCell_coherentTail, largeCell_theta] at he
  rw [trialSequence, dite_eq_left hn]
  refine he.trans ?_
  obtain ⟨ht,ht'⟩ := trialTail_bound S hd hn.1
  have hq := scaledG_quarter_bound S hS hC hc hn.1
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul hq ht' ht (by positivity)) hb
  rw [mul_comm _ (trialTail S n)] at hm
  have hL : (0:ℝ) < n := by exact_mod_cast hn.1
  exact hm.trans_eq (by field_simp)

private theorem combine_rates (x y z w b t A D E : ℝ)
    (ht : 1 ≤ t) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hx : |x - (y - b*z)| ≤ E/t^2) (hy : |y - t^2/2| ≤ 2*D/t^2)
    (hz : |z - t^2/2*w| ≤ A/t) :
    |x - t^2/2*(1-b*w)| ≤ (E+2*D+|b| * A) * (1/t) := by
  have ht₀ : 0 < t := by linarith
  have htt : t ≤ t^2 := by nlinarith
  rw [show x - t^2/2*(1-b*w) = (x - (y - b*z)) + (y - t^2/2) +
    (-b)*(z - t^2/2*w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg]
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add
    (hx.trans (div_le_div_of_nonneg_left hE ht₀ htt))
    (hy.trans (div_le_div_of_nonneg_left (by positivity) ht₀ htt))))
    (mul_le_mul_of_nonneg_left hz (abs_nonneg b))).trans_eq ?_
  ring

/-- The absolute error term in the trial energy is O(1/n), including at the
collapse threshold. The constant and the onset of the estimate are uniform
over all nonnegative thicknesses. -/
theorem trialSequence_bound {S : Torus} (hS : S.N = 1) (b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ {a : ℝ}, 0 ≤ a →
      |energy a b (trialSequence hS n).2 -
        (n:ℝ)^2 / 2 * (1 - b / collapseThreshold a)| ≤ M * (1/(n:ℝ)) := by
  obtain ⟨A,hA,hz⟩ := scaledFG_bound S hS
  obtain ⟨D,hD,hd⟩ := gaussianError_majorant S
  obtain ⟨E,hE,he⟩ := trialSequence_error_bound hS b
  refine ⟨E+2*D+|b| * A, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, he] with n hn hx
  intro a ha
  rw [collapseThreshold, div_inv_eq_mul]
  have hL : (0:ℝ) < n := by exact_mod_cast hn
  refine combine_rates _ _ _ _ _ _ _ _ _ (by exact_mod_cast hn) hD hE (hx ha) ?_ (hz ha hn)
  rw [scaledTheta_error S hS hn (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (gaussianError_nonneg S (by positivity))]
  exact (hd _ (by positivity)).trans_eq (by ring)

theorem trialSequence_rate {S : Torus} (hS : S.N = 1) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (fun n : ℕ => energy a b (trialSequence hS n).2 -
      (n : ℝ)^2 / 2 * (1 - b / collapseThreshold a)) =O[atTop] (fun n : ℕ => 1/(n:ℝ)) := by
  obtain ⟨M,_,h⟩ := trialSequence_bound hS b
  refine IsBigO.of_bound M ?_
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hn ha

end Vortex
