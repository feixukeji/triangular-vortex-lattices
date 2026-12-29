import ExactFourier.BandLoss
import ExactFourier.JointDistance

/-! # Choosing the annulus width in terms of the six-mode loss -/
noncomputable section
open SQ SQ.Torus
open scoped Real
namespace Vortex.Rigidity
set_option maxHeartbeats 900000

theorem choose_width {s D δ : ℝ} (hs : 0 < s) (hD : 0 < D)
    (hδ : 0 ≤ δ) (hsmall : 10^180 * δ ≤ s^4) :
    ∃ w : ℝ, 0 < w ∧ w ≤ s/1000 ∧ w^2*D ≤ s^4/10^40 ∧
      ∀ F : ℝ, (6-F)*w^2 ≤ 10^17*δ →
        F*s^2 ≤ (6-D)*s^2 + 2*(D/100*s^2 + 10^23*δ) →
        D*s^2 ≤ 10^25*δ := by
  by_cases h : (s/1000)^2*D ≤ s^4/10^40
  · refine ⟨s/1000,by positivity,le_rfl,h,?_⟩
    intro F hlo hup
    linarith only [hlo,hup,hδ]
  let w := √(s^4/10^40/D)
  have hw : 0 < w := by unfold w; positivity
  have he : w^2*D = s^4/10^40 := by
    rw [show w = _ from rfl,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hD.ne']
  have hu : w ≤ s/1000 := by
    apply le_of_sq_le_sq _ (by positivity)
    exact le_of_mul_le_mul_right (he.le.trans (le_of_not_ge h)) hD
  refine ⟨w,hw,hu,he.le,?_⟩
  intro F hlo hup
  have h₁ : 6-F ≤ D/100 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw)
    linarith only [hlo,hsmall,hδ,he]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg s),hup,hδ]

theorem narrow_mass {s F δ : ℝ} (hs : 0 < s) (hδ : 0 ≤ δ) (hsmall : 10^180 * δ ≤ s^4)
    (hlo : (6-F)*(s^2/1000)^2 ≤ 10^17*δ) : 6 - 1/10^60 ≤ F := by
  apply le_of_mul_le_mul_right _ (show 0 < s^4 by positivity)
  linarith only [hlo,hδ,hsmall]

theorem frame_distance {T : Torus} (u : State T) {s : ℝ} (hs : 0 < s)
    (hmin : Separated T s) {a b : Label} (hf : Frame T a b)
    (hd : loss u a b * s^2 ≤ 10^25 * nodeGap u) :
    ∃ (v : Sp u.phase) (hv : ‖v‖ = 1), Triangular (State.mk u.phase v hv) ∧
      s^4 * ‖u.u-v‖^2 ≤ 10^181 * nodeGap u := by
  obtain ⟨r,hr,hc,ha,hb⟩ := hf.oriented
  obtain ⟨v,hv,ht,he⟩ := joint_distance u hr hc a b ha hb hs hmin
  refine ⟨v,hv,ht,?_⟩
  have h := he.trans (mul_le_mul_of_nonneg_left (loss_bounds u hf).2 (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg s),hd,nodeGap_nonneg u]

theorem large_gap {T : Torus} (u : State T) (hc : Compatible T) {s : ℝ}
    (hl : s^4 ≤ 10^180 * nodeGap u) :
    ∃ (v : Sp u.phase) (hv : ‖v‖ = 1), Triangular (State.mk u.phase v hv) ∧
      s^4 * ‖u.u-v‖^2 ≤ 10^181 * nodeGap u := by
  obtain ⟨v,hv,ht,_⟩ := compatible_attainment hc u.phase
  refine ⟨v,hv,ht,?_⟩
  have hh := norm_sub_le u.u v
  rw [u.unit,hv] at hh
  apply (mul_le_mul hl (pow_le_pow_left₀ (norm_nonneg _) hh 2)
    (sq_nonneg _) (mul_nonneg (by norm_num) (nodeGap_nonneg u))).trans
  linarith only [nodeGap_nonneg u]

end Vortex.Rigidity
end
