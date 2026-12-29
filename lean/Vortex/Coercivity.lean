import Vortex.Decomposition
import ExactEnergy.Sharpness
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform contact control below the guaranteed threshold

A tangent inequality for W and the first moment give a strictly positive
constant multiplying the contact energy. This compactness estimate does not
require interpolation or an assumption on the geometry of the period cell.
-/
noncomputable section
open SQ MeasureTheory Set Filter TriangularVortexLattices
open SQ.Torus (sk)
open TriangularVortexLattices.ExactCertificates TriangularVortexLattices.ExactEnergy
open scoped Real Topology
namespace Vortex

variable {T : Torus}

private lemma v_le_three_twentieths : v ≤ 3/20 := by
  have h : Real.sqrt 3 ≤ 9/5 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [v, beta, div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]

/-- A global affine minorant of the second rational profile. -/
theorem W_minorant {c t : ℝ} (hc : 0 < c) (hc' : c < 1) (ht : 0 ≤ t) :
    1/4 + 3*(v-t) ≤ W c t := by
  have hd := D_pos hc hc'.le ht
  have h : 2*(1-t) - D c t ≤ (t-1)^2 / D c t := by
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (1-t-D c t)]
  have hd' : D c t ≤ 1 + t := by unfold D; nlinarith
  rw [W]
  linarith [p_le_sum hc.le hc'.le,v_le_three_twentieths]

theorem contact_le_profile_W (u : State T) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    1/4 * spectrum u (G 1) ≤ spectrum u (profile (W c)) := by
  have ht : HasSum (fun k => beta * sk T k * G 1 (sk T k) * q u k)
      (v * spectrum u (G 1)) := by
    rw [show v = beta / (2 * π) from rfl, ← t_identity]
    apply Summable.hasSum
    simpa only [mul_assoc] using
      (summable_mul_q u (summable_x_G T one_pos)).mul_left beta
  have hg : HasSum (fun k => G 1 (sk T k) * q u k) (spectrum u (G 1)) :=
    (summable_Gq u one_pos).hasSum
  have h := (hg.mul_left (1/4)).add (((hg.mul_left v).sub ht).mul_left 3)
  rw [sub_self,mul_zero,add_zero] at h
  rw [← h.tsum_eq]
  refine h.summable.tsum_le_tsum ?_ (summable_profile_W u hc hc')
  intro k
  have hm := mul_le_mul_of_nonneg_right
    (W_minorant hc hc' (mul_nonneg beta_pos.le (sk_nonneg T k)))
    (mul_nonneg (G_pos 1 (sk T k)).le (q_bounds u k).1)
  unfold profile
  linarith only [hm]

def contactFactor (a : ℝ) := b₁ a * (moment a 1 1 - moment a 1 2) / 4

theorem contactFactor_pos {a : ℝ} (ha : 0 ≤ a) : 0 < contactFactor a :=
  div_pos (mul_pos (b₁_pos ha) (moment_one_sub_two_pos ha one_pos)) (by norm_num)

theorem energy_coercive (u : State T) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ b₁ a) :
    contactFactor a * spectrum u (G 1) ≤ energy a b u := by
  refine le_trans ?_ ((energy_strictAnti u ha).antitone hb)
  rw [energy_integral u ha (b₁ a),sub_self,zero_mul,add_zero]
  have hi : IntegrableOn (fun z => s z * (1-s z) * lambdaDensity a 1 z) (Ioi 0) := by
    refine ((integrableOn_moment ha one_pos 1).sub (integrableOn_moment ha one_pos 2)).congr ?_
    filter_upwards with z
    simp only [Pi.sub_apply]
    ring
  rw [contactFactor, ← integral_scaled_W_coeff ha one_pos, show ∀ t : ℝ,
    b₁ a * t / 4 * spectrum u (G 1) = b₁ a * (t * (1/4 * spectrum u (G 1))) by intro; ring,
    ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (b₁_pos ha).le
  refine integral_mono_ae (hi.mul_const _) (integral_profile_W u ha).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hs := s_pos hz
  have hs' := s_lt_one hz
  have hm := mul_le_mul_of_nonneg_left (contact_le_profile_W u hs hs')
    (mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hs'.le)) (lambdaDensity_pos a one_pos hz).le)
  linarith only [hm]

/-- The guaranteed endpoint lies strictly below the collapse threshold. -/
theorem b₁_lt_collapse {a : ℝ} (ha : 0 ≤ a) : b₁ a < collapseThreshold a := by
  by_contra! he
  have hc : contactFactor a ≤ 0 := by
    apply (isGLB_at_collapse ha).2
    rintro _ ⟨T,u,rfl⟩
    exact (le_mul_of_one_le_right (contactFactor_pos ha).le (one_le_contact u)).trans
      (energy_coercive u ha he)
  exact (contactFactor_pos ha).not_ge hc

end Vortex
