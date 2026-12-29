import ExactIntegration.SquareNumerics
import Vortex.Decomposition

/-!
# The strict 1.65 percent uniform relative bound

The rational shell enclosures apply to all positive values of z. The
zeroth-order comparison follows by integration. The sharper lower bound
uses the polynomial primitive from SquarePolynomial and the two
consecutive differences of the moment recurrence.
-/

noncomputable section
open SQ Real MeasureTheory Set
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates

namespace Vortex

open SquareBounds SquareBounds.Shape

/-- The square comparison function from §4.1. -/
def HΔ (u : ℝ) := Δ (profile (U u)) / Δθ 1

private theorem eval_theta (T : Torus) (h : T.N = 1) {a : ℝ} (ha : 0 ≤ a) :
    Eval a (fun u => theta T (profile (U u))) (theta T (FG a)) := by
  obtain ⟨w⟩ := state_nonempty T
  simpa only [Eval,theta,dipole,FG,spectrum,q_one_flux w h,mul_one] using integral_profile_U w ha

theorem eval_HΔ {a : ℝ} (ha : 0 ≤ a) : Eval a HΔ (b₂ a)⁻¹ := by
  have h := (eval_theta squareTorus squareTorus_N ha).sub (eval_theta triTorus triTorus_N ha)
  have hd : (b₂ a)⁻¹ = (Δθ 1)⁻¹ * Δ (FG a) := by
    rw [b₂,inv_div,div_eq_inv_mul]
  rw [hd,show HΔ = (fun u => (Δθ 1)⁻¹ * Δ (profile (U u))) by
    ext u; rw [HΔ,div_eq_inv_mul]]
  exact h.mul _

private theorem eval_C {a : ℝ} (ha : 0 ≤ a) : Eval a (C v) (b₁ a)⁻¹ :=
  ⟨(integral_C_moments ha one_pos).1,by rw [b₁,inv_inv]⟩

private theorem theta_W (B : Shape) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    theta (cell B) (profile (W u)) =
      theta (cell B) (corrG u) - p u * theta (cell B) (G 1) := by
  unfold theta
  rw [← tsum_mul_left, ← (corr_envelope B hu hu').1.tsum_sub
    ((summable_G (cell B) one_pos).mul_left _)]
  apply tsum_congr
  intro k
  unfold profile W corrG corr
  ring

private theorem theta_U (B : Shape) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    theta (cell B) (profile (U u)) =
      C v u * theta (cell B) (G 1) -
      u * (1-u) * (theta (cell B) (corrG u) - p u * theta (cell B) (G 1)) := by
  have h : (cell B).N = 1 := by cases B <;> rfl
  obtain ⟨w⟩ := state_nonempty (cell B)
  have he : u * (1-u) * theta (cell B) (profile (W u)) =
      C v u * theta (cell B) (G 1) - theta (cell B) (profile (U u)) := by
    simpa only [spectrum,theta,q_one_flux w h,mul_one] using profile_identity w hu hu'
  rw [theta_W B hu hu'.le] at he
  linarith

theorem HΔ_identity {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    HΔ u = C v u - u*(1-u) * (Δ (corrG u) / Δθ 1 - p u) := by
  have he : Δ (profile (U u)) =
      C v u * Δθ 1 - u * (1-u) * (Δ (corrG u) - p u * Δθ 1) := by
    have hs := theta_U square hu hu'
    have ht := theta_U triangle hu hu'
    simp only [cell] at hs ht
    unfold Δθ Δ
    rw [hs,ht]
    ring
  rw [HΔ,he]
  have hp := Δθ_pos (le_refl (1:ℝ))
  field_simp

theorem HΔ_bounds {z : ℝ} (hz : 0 < z) :
    minor (s z) + 0.9835 * C v (s z) < HΔ (s z) ∧ HΔ (s z) < C v (s z) := by
  have hu := s_pos hz
  have hu' := s_lt_one hz
  have hp := Δθ_pos (le_refl (1:ℝ))
  obtain ⟨hl,hh⟩ := correction_enclosure hz
  have hi := (lt_div_iff₀ hp).mpr hl
  have hj := (div_lt_iff₀ hp).mpr hh
  rw [HΔ_identity hu hu']
  have hw := mul_pos hu (sub_pos.mpr hu')
  constructor
  · have h := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.mpr hj) hw
    linarith [minor_lt hu v_enclosure]
  · exact sub_lt_self _ (mul_pos hw (sub_pos.mpr hi))

theorem reciprocal_b₂_bounds {a : ℝ} (ha : 0 ≤ a) :
    0.9835 * (b₁ a)⁻¹ < (b₂ a)⁻¹ ∧ (b₂ a)⁻¹ < (b₁ a)⁻¹ := by
  have hc := eval_C ha
  have hh := eval_HΔ ha
  obtain ⟨m,hm,he⟩ := eval_minor ha
  refine ⟨?_,hh.lt hc (fun _ hz => (HΔ_bounds hz).2)⟩
  have h := (he.add (hc.mul 0.9835)).lt hh (fun _ hz => (HΔ_bounds hz).1)
  linarith

theorem b₁_lt_b₂ {a : ℝ} (ha : 0 ≤ a) : b₁ a < b₂ a :=
  (inv_lt_inv₀ (b₂_pos ha) (b₁_pos ha)).mp (reciprocal_b₂_bounds ha).2

/-- The relative-error bound of Theorem 1(ii), uniformly at all thicknesses. -/
theorem square_relative_error {a : ℝ} (ha : 0 ≤ a) :
    0 < 1 - b₁ a / b₂ a ∧ 1 - b₁ a / b₂ a < 0.0165 := by
  refine ⟨sub_pos.mpr ((div_lt_one (b₂_pos ha)).mpr (b₁_lt_b₂ ha)),?_⟩
  have h := mul_lt_mul_of_pos_right (reciprocal_b₂_bounds ha).1 (b₁_pos ha)
  rw [mul_assoc,inv_mul_cancel₀ (b₁_pos ha).ne',mul_one, ← div_eq_inv_mul] at h
  linarith

end Vortex
