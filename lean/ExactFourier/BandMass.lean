import ExactCertificates.ShellLift
import ExactFourier.ContactGeometry

/-! # A lower bound for the mass near the first triangular shell

Interpolate the negative value and slope of the normalized band indicator
at the first node, with zero jets elsewhere. The resulting Fourier difference
lets us compare the mass in the band with its triangular value via `nodeGap`.
-/

noncomputable section
open SQ SQ.Torus Filter TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real

namespace Vortex.Rigidity

set_option maxHeartbeats 1000000

private def bandTest (w x : ℝ) : ℝ := if |beta*x - 1| ≤ w then 1 else 0

private lemma band_support (T : Torus) (w : ℝ) :
    ∃ S : Finset Label, (∀ k, k ∈ S ↔ |rad T k - 1| ≤ w) ∧
      ∀ a : Label → ℝ, HasSum (fun k => bandTest w (sk T k) * a k) (∑ k ∈ S, a k) := by
  have hf : {k : Label | |rad T k - 1| ≤ w}.Finite := by
    have he := (summable_G T one_pos).tendsto_cofinite_zero.eventually
      (gt_mem_nhds (G_pos 1 ((w+1)/beta)))
    refine (eventually_cofinite.mp he).subset ?_
    intro k hk
    have h : sk T k ≤ (w+1)/beta := by
      rw [le_div_iff₀ beta_pos, mul_comm]
      change |beta * sk T k - 1| ≤ w at hk
      linarith only [(abs_le.mp hk).2]
    exact not_lt.mpr (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left h (by positivity))))
  let S := hf.toFinset
  have hS (k : Label) : k ∈ S ↔ |beta * sk T k - 1| ≤ w := hf.mem_toFinset
  refine ⟨S,hS,fun a => ?_⟩
  have he : (∑ k ∈ S, bandTest w (sk T k) * a k) = ∑ k ∈ S, a k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [bandTest, ite_eq_left ((hS k).mp hk), one_mul]
  rw [← he]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  rw [bandTest, ite_eq_right (mt (hS k).mpr hk), zero_mul]

private lemma band_theta {w : ℝ} (hw : 0 < w) : 6 ≤ theta triTorus (bandTest w) := by
  obtain ⟨S,hS,hs⟩ := band_support triTorus w
  let A : Finset Label := {![1,0], ![-1,0], ![0,1], ![0,-1], ![1,-1], ![-1,1]}
  have hA : A.card = 6 := by unfold A; decide
  have hsub : A ⊆ S := by
    intro k hk
    have hr : rad triTorus k = 1 := by
      rw [rad, sk, ak, triTorus_N, Nat.cast_one, div_one, norm_tri_lat_sq,
        mul_div_cancel₀ _ triBeta_pos.ne']
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    rw [hS, hr, sub_self, abs_zero]
    exact hw.le
  have he := (hs (fun _ => 1)).tsum_eq
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at he
  rw [theta, he]
  exact_mod_cast hA ▸ Finset.card_le_card hsub

private def bandRate : ℝ := π * (17/50)

private lemma band_rate_bounds : 0 ≤ bandRate ∧ bandRate ≤ 2 := by
  unfold bandRate
  constructor <;> linarith [Real.pi_pos, Real.pi_lt_four]

private lemma exp_band_rate : Real.exp bandRate ≤ 9 := by
  apply (Real.exp_le_exp.mpr band_rate_bounds.2).trans
  rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
  exact (mul_self_le_mul_self (Real.exp_pos _).le Real.exp_one_lt_three.le).trans (by norm_num)

private def bandProfile (w t : ℝ) : ℝ := if |t-1| ≤ w then Real.exp (bandRate*t) else 0
private def bandValue (n : ℤ) : ℝ := if n = 1 then -Real.exp bandRate else 0
private def bandSlope (n : ℤ) : ℝ := bandRate * bandValue n

private lemma band_restore (w x : ℝ) : bandTest w x = restore (bandProfile w) x := by
  rw [restore_vortex, bandTest, bandProfile]
  split
  · rw [Vortex.G, ← Real.exp_add,
      show -(π * (17/50*beta) * x) + bandRate * (beta*x) = 0 by unfold bandRate; ring,
      Real.exp_zero]
  · rw [mul_zero]

private lemma band_input :
    Summable (inputNorm bandValue bandSlope) ∧ (∑' k, inputNorm bandValue bandSlope k) ≤ 3000 := by
  have hz : ∀ k : ℕ, k ≠ 1 → inputNorm bandValue bandSlope k = 0 := by
    intro k hk
    have hn : (k:ℤ) ≠ 1 := by omega
    simp [inputNorm, bandSlope, bandValue, hn, jetNorm, nodeJet]
  have hs := hasSum_single 1 hz
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, inputNorm, Nat.cast_one]
  apply (jetNorm_bound one_mem_nodes _ _).trans
  have hv : |bandValue 1| ≤ 9 := by
    simpa [bandValue, abs_of_pos (Real.exp_pos _)] using exp_band_rate
  have hd : |bandSlope 1| ≤ 18 := by
    rw [bandSlope, abs_mul, abs_of_nonneg band_rate_bounds.1]
    exact (mul_le_mul band_rate_bounds.2 hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [Int.cast_one]
  have hm : max |bandValue 1| |bandSlope 1| ≤ 18 := max_le (by linarith) hd
  exact (mul_le_mul (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
    (by norm_num : (0:ℝ) ≤ 42)) hm (by positivity) (by norm_num)).trans (by norm_num)

private lemma band_cancel {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1/100) {n : ℤ} (hn : n ∈ nodes) :
    bandProfile w n + bandValue n = 0 := by
  by_cases h : n = 1
  · simp [h, bandProfile, bandValue, hw.le]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := hn.1; omega)
  have he : ¬ |(n:ℝ)-1| ≤ w := by linarith only [le_abs_self ((n:ℝ)-1), hw', hn']
  simp [bandProfile, bandValue, h, he]

-- Subtract the linear part before applying the stationary Taylor estimate.
private lemma band_taylor {F : ℝ → ℝ} {n t : ℝ} (hs : ContDiff ℝ 2 F)
    (hc : ∀ x, 0 ≤ x → |iteratedDeriv 2 F x| ≤ 2*10^15) (hn : 0 ≤ n) (ht : 0 ≤ t) :
    -(10^15 * (t-n)^2) ≤ F t - (F n + (t-n)*deriv F n) := by
  let H (x : ℝ) := F x - x * deriv F n
  have hH : ContDiff ℝ 2 H := hs.sub (contDiff_id.mul contDiff_const)
  have hd : deriv H = fun x => deriv F x - deriv F n := by
    funext x
    have hx : HasDerivAt H (deriv F x - 1 * deriv F n) x :=
      (hs.differentiable (by norm_num) x).hasDerivAt.sub
        ((hasDerivAt_id' x).mul_const (deriv F n))
    rw [hx.deriv, one_mul]
  have h₀ : deriv H n = 0 := by simp only [hd, sub_self]
  have h₂ : ∀ x, 0 ≤ x → |iteratedDeriv 2 H x| ≤ 2*10^15 := by
    intro x hx
    have hh := hc x hx
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hh ⊢
    rw [hd, deriv_sub_const]
    exact hh
  have h := (abs_le.mp (stationary_taylor hH h₀ h₂ hn ht)).1
  unfold H at h
  linarith only [h]

-- Inside the band the exponential dominates its tangent. Outside, the
-- squared distance to the first node is at least w².
private lemma band_affine {w t : ℝ} (hw : 0 < w) {n : ℤ} (ht : |t-n| ≤ 3) :
    -(90/w^2 * (t-n)^2) ≤ bandProfile w t + (bandValue n + (t-n)*bandSlope n) := by
  by_cases hn : n = 1
  · subst n
    rw [Int.cast_one] at ht ⊢
    have he : bandValue 1 + (t-1)*bandSlope 1 = -(Real.exp bandRate * (1 + bandRate*(t-1))) := by
      simp only [bandSlope, bandValue, ite_true]
      ring
    rw [he, ← sub_eq_add_neg, bandProfile]
    split
    · have hh : Real.exp bandRate * (1 + bandRate*(t-1)) ≤ Real.exp (bandRate*t) := by
        rw [show bandRate*t = bandRate + bandRate*(t-1) by ring, Real.exp_add, add_comm 1]
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      exact (neg_nonpos.mpr (by positivity)).trans (sub_nonneg.mpr hh)
    next h =>
      have ha : 1 + bandRate*(t-1) ≤ 10 := by
        linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) band_rate_bounds.1,
          band_rate_bounds.2]
      have hb : Real.exp bandRate * (1 + bandRate*(t-1)) ≤ 90 :=
        (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans (by linarith only [exp_band_rate])
      have hsq : w^2 ≤ (t-1)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hw.le (not_le.mp h).le 2
      rw [zero_sub]
      apply neg_le_neg
      apply hb.trans
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hsq (by norm_num)
  · simp only [bandSlope, bandValue, ite_eq_right hn, mul_zero, add_zero]
    apply (neg_nonpos.mpr (by positivity)).trans
    unfold bandProfile
    split <;> positivity

private lemma band_lower {w t : ℝ} (hw : 0 < w) (hw' : w ≤ 1/100) {F : ℝ → ℝ}
    (hs : ContDiff ℝ 2 F) (hj : ∀ n ∈ nodes, F n = bandValue n ∧ deriv F n = bandSlope n)
    (hc : ∀ x, 0 ≤ x → |iteratedDeriv 2 F x| ≤ 2*10^15) (ht : 0 ≤ t) :
    -(10^17/w^2) * integerDist nodes t ^ 2 ≤ bandProfile w t + F t := by
  obtain ⟨n,hn,he,_⟩ := nearest_node ht
  have hd := node_distance_le_three ht
  rw [he] at hd
  have ha := band_affine hw hd
  have hr := band_taylor hs hc (show (0:ℝ) ≤ n by exact_mod_cast hn.1.le) ht
  rw [(hj n hn).1, (hj n hn).2] at hr
  have hb : 10^15 + 90/w^2 ≤ 10^17/w^2 := by
    rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hw.le hw' 2]
  rw [he, sq_abs, neg_mul]
  apply (neg_le_neg (mul_le_mul_of_nonneg_right hb (sq_nonneg _))).trans
  linarith only [ha, hr]

private theorem band_gap (I : FiniteInverse (-1)) {T : Torus} (u : State T) {w : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1/100) :
    -(10^17/w^2) * nodeGap u ≤ deficit u (bandTest w) := by
  obtain ⟨P,F,_,hP,hs,hj,hc⟩ := interpolate (by norm_num : |(-1:ℝ)| = 1) I
    bandValue bandSlope band_input.1
  have h₂ (t : ℝ) (ht : 0 ≤ t) : |iteratedDeriv 2 F t| ≤ 2*10^15 := by
    linarith only [hc t ht, band_input.2]
  have he (x : ℝ) : corrected (bandTest w) 0 P x =
      Vortex.G ((17/50)*beta) x * (bandProfile w (beta*x) + F (beta*x)) := by
    have hg := hP x
    rw [restore_vortex] at hg
    rw [corrected, zero_mul, sub_zero, band_restore, restore_vortex, mul_add, hg]
    ring
  refine gap_from_correction u (bandTest w) 0 P ?_ ?_ le_rfl nodeWeight (-(10^17/w^2))
    nodeWeight_zero (summable_nodeWeight T) ?_
  · intro T v
    obtain ⟨_,_,h⟩ := band_support T w
    exact (h (q v)).summable
  · rintro x _ ⟨n,hn,hx⟩
    have hn' := shells_subset_nodes hn
    rw [he, hx, (hj n hn').1, band_cancel hw hw' hn', mul_zero]
  · intro x hx
    rw [he, nodeWeight, ite_eq_right hx.ne', mul_left_comm]
    exact mul_le_mul_of_nonneg_left (band_lower hw hw' (hs 2) hj h₂ (mul_pos beta_pos hx).le)
      (G_pos _ _).le

/-- The first band carries mass at least six up to an explicit node-gap error. -/
theorem band_mass (I : FiniteInverse (-1)) {T : Torus} (u : State T) {w : ℝ} (hw : 0 < w)
    (hw' : w ≤ 1/100) : ∃ S : Finset Label, (∀ x ∈ S, |rad T x - 1| ≤ w) ∧
      (6 - ∑ x ∈ S, q u x) * w^2 ≤ 10^17 * nodeGap u := by
  obtain ⟨S,hS,hs⟩ := band_support T w
  refine ⟨S,fun x hx => (hS x).mp hx,?_⟩
  have h := mul_le_mul_of_nonneg_right (band_gap I u hw hw') (sq_nonneg w)
  rw [deficit, spectrum, (hs (q u)).tsum_eq, neg_mul, neg_mul, div_mul_eq_mul_div,
    div_mul_cancel₀ _ (pow_ne_zero 2 hw.ne')] at h
  linarith only [h, mul_le_mul_of_nonneg_right (band_theta hw) (sq_nonneg w)]


end Vortex.Rigidity
end
