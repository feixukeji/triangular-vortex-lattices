module

public import ExactCertificates.NodeBounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The common large-K targets of §8

The bounds use the analytic product coefficient at the first interpolation
node. Both choices of the rational factor are covered at once.
-/

@[expose] public section
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real

def sigma (K : ℝ) := π * (K / (√3 / 2) - 17 / 50)

theorem sigma_large {K : ℝ} (h : 9 ≤ K) : 31 < sigma K := by
  have hr : √3 < 7 / 4 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hq : 72 / 7 < K / (√3 / 2) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith)
  unfold sigma
  have h₀ : (0:ℝ) < 72 / 7 - 17 / 50 := by norm_num
  refine lt_trans ?_ (mul_lt_mul_of_pos_left (sub_lt_sub_right hq (17/50)) pi_pos)
  linarith [pi_gt_d4]

def largeU (d c : ℝ) := (d + c)⁻¹

def largeFactor (s c x : ℝ) := 1 - c * x / (1 + (1 - s) * x)

def largeProfile (s d c x : ℝ) :=
  nodeQ 1 * largeU d c * exp (-d * x) * largeFactor s c x

def largeAmplitude (d c a : ℝ) := a * nodeQ 1 * largeU d c * exp d

variable {s d c x : ℝ}

theorem largeU_bounds (hd : 31 < d) (hc : -1 ≤ c) :
    0 < largeU d c ∧ largeU d c < 1 / 30 := by
  have h : 30 < d + c := by linarith
  unfold largeU
  rw [← one_div]
  exact ⟨by have hp : 0 < d + c := by linarith
            positivity, one_div_lt_one_div_of_lt (by norm_num) h⟩

theorem largeAmplitude_bounds (hd : 31 < d) (hc : -1 ≤ c)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 4) :
    0 < largeAmplitude d c a ∧ largeAmplitude d c a ≤ 4 * nodeQ 1 * exp d := by
  have hq := nodeQ_first_pos
  obtain ⟨hu,hu'⟩ := largeU_bounds hd hc
  unfold largeAmplitude
  refine ⟨by positivity, ?_⟩
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity)
    (by linarith : largeU d c ≤ 1)).trans (mul_le_mul_of_nonneg_right ha' hq.le))
      (exp_pos _).le

theorem largeProfile_upper (hd : D s (1+x) ≠ 0) (d : ℝ) :
    largeAmplitude d 4 4 * exp (-d * (1+x)) *
      (1/4 + (1 - (1+x)) / D s (1+x)) = largeProfile s d 4 x := by
  have he : 1 + (1-s)*x = D s (1+x) := by unfold D; ring
  unfold largeAmplitude largeProfile largeFactor
  rw [mul_assoc _ (exp d), ← exp_add, show d + -d*(1+x) = -d*x by ring, he]
  field_simp
  ring

theorem largeProfile_lower (hd : D s (1+x) ≠ 0) (d : ℝ) :
    largeAmplitude d (-20*s/21) (20/21) * exp (-d * (1+x)) *
      (1/20 + U s (1+x)) = largeProfile s d (-20*s/21) x := by
  have he : 1 + (1-s)*x = D s (1+x) := by unfold D; ring
  unfold largeAmplitude largeProfile largeFactor U
  rw [mul_assoc _ (exp d), ← exp_add, show d + -d*(1+x) = -d*x by ring, he]
  field_simp
  unfold D
  ring

@[simp] theorem largeProfile_zero (s d c : ℝ) :
    largeProfile s d c 0 = nodeQ 1 * largeU d c := by
  simp [largeProfile, largeFactor]

theorem largeProfile_jet (s : ℝ) (hd : 31 < d) (hc : -1 ≤ c) :
    HasDerivAt (largeProfile s d c) (-(nodeQ 1)) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  have h₁ := (h.const_mul (-d)).exp
  have h₂ := ((h.const_mul c).div ((h.const_mul (1-s)).const_add 1)
    (by norm_num)).const_sub 1
  have hp : d + c ≠ 0 := by linarith
  convert ((h₁.const_mul (nodeQ 1 * largeU d c)).mul h₂) using 1
  · rfl
  simp [largeU]
  field_simp
  ring

private theorem large_exponential (hd : 31 < d) : 63 * (d + 4) ≤ exp (d/4) := by
  have h₀ : (2205:ℝ) < exp (31/4) := by
    rw [show (31:ℝ)/4 = 7 * 1 + 3/4 by norm_num, exp_add, ← Nat.cast_ofNat (n := 7),
      exp_nat_mul]
    refine lt_of_lt_of_le ?_ (mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 7)
      (quadratic_le_exp_of_nonneg (x := 3/4) (by norm_num)) (by norm_num) (by positivity))
    norm_num
  rw [show d/4 = 31/4 + (d-31)/4 by ring, exp_add]
  exact le_trans (by linarith) (mul_le_mul h₀.le (add_one_le_exp ((d-31)/4))
    (by linarith) (exp_pos _).le)

theorem largeProfile_far_left (hd : 31 < d) (hs : 0 < s) (hs' : s ≤ 1)
    (hc : -20*s/21 ≤ c) (hc' : c ≤ 4) (hx : -1 ≤ x) (hx' : x ≤ -1/4) :
    3 * nodeQ 1 ≤ largeProfile s d c x := by
  have hd₀ : 0 < d := by linarith
  have hp : 0 < d + c := by linarith
  have hden : 0 < 1 + (1-s)*x := by nlinarith
  have hF : 1/21 ≤ largeFactor s c x := by
    rw [largeFactor, le_sub_comm, div_le_iff₀ hden]
    nlinarith only [mul_le_mul_of_nonpos_right hc (by linarith : x ≤ 0), hx]
  have hE : 63 * (d + c) ≤ exp (-d*x) :=
    le_trans (by linarith) <| (large_exponential hd).trans <| exp_le_exp.mpr (by nlinarith)
  unfold largeProfile largeU
  have hq := nodeQ_first_pos
  calc
    3 * nodeQ 1 = nodeQ 1 * (d+c)⁻¹ * (63*(d+c)) * (1/21) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- Multiplication by the positive normalization gives back H. -/
private theorem normalized_profile (s x : ℝ) (hd : 31 < d) (hc : -1 ≤ c)
    (he : 1 - (d+c)*x + 5*(d+c)*x^2 ≤ exp (-d*x) * largeFactor s c x) :
    nodeQ 1 * (largeU d c - x + 5*x^2) ≤ largeProfile s d c x := by
  have hp : 0 < d + c := by linarith
  have hq := nodeQ_first_pos
  unfold largeProfile largeU
  calc
    _ = nodeQ 1 * (d+c)⁻¹ * (1 - (d+c)*x + 5*(d+c)*x^2) := by field_simp
    _ ≤ _ := by rw [mul_assoc _ (exp _)]; gcongr

theorem largeProfile_near_left (hd : 31 < d) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 4) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/4) :
    nodeQ 1 * (largeU d c - -y + 5*(-y)^2) ≤ largeProfile s d c (-y) := by
  have hd₀ : 0 < d := by linarith
  have hden : 3/4 ≤ 1 + (1-s)*(-y) := by nlinarith
  have hF : 1 + c*y - 2*y^2 ≤ largeFactor s c (-y) := by
    rw [largeFactor, le_sub_comm, div_le_iff₀ (by linarith)]
    have h : 0 ≤ c*(1-s) + 2*(1 + (1-s)*(-y)) := by nlinarith
    nlinarith only [mul_nonneg h (sq_nonneg y)]
  have hL : 1 - 3/2*y ≤ largeFactor s c (-y) := by
    nlinarith only [hF, mul_le_mul_of_nonneg_right hc hy, mul_le_mul_of_nonneg_right hy' hy]
  have hP : 5/8 ≤ largeFactor s c (-y) := by linarith
  have hcoef : 5*(d+c) ≤ 5*d^2/16 - 3*d/2 - 2 := by
    nlinarith only [hd, hc', sq_nonneg (d-31)]
  apply normalized_profile _ _ hd hc
  rw [neg_mul_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (quadratic_le_exp_of_nonneg (show 0 ≤ d*y by positivity)) (by linarith))
  linarith only [hF, mul_le_mul_of_nonneg_left hL (show 0 ≤ d*y by positivity),
    mul_le_mul_of_nonneg_left hP (sq_nonneg (d*y)), mul_le_mul_of_nonneg_right hcoef (sq_nonneg y)]

private theorem exp_rational_lower {v : ℝ} (hv : 0 ≤ v) :
    1 - v + v^2/(2+v) ≤ exp (-v) := by
  rw [show 1 - v + v^2/(2+v) = (2-v)/(2+v) by field_simp; ring]
  rcases lt_or_ge v 2 with h | h
  · have h₂ : 0 < 2-v := by linarith
    rw [exp_neg, ← inv_div, inv_le_inv₀ (by positivity) (exp_pos _)]
    exact exp_le_two_add_div_two_sub hv h
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (exp_pos _).le

theorem largeProfile_near_right (hd : 31 < d) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 4) (hx : 0 ≤ x) (hx' : x ≤ 2/25) :
    nodeQ 1 * (largeU d c - x + 5*x^2) ≤ largeProfile s d c x := by
  have hd₀ : 0 < d := by linarith
  have hden : 1 ≤ 1 + (1-s)*x := by nlinarith
  have hF : 1 - c*x - x^2 ≤ largeFactor s c x := by
    rw [largeFactor, le_sub_comm, div_le_iff₀ (by linarith)]
    have h : 0 ≤ c*(1-s) + (1 + (1-s)*x) := by nlinarith
    nlinarith only [mul_nonneg h (sq_nonneg x)]
  have hcoef : (6*d+21)*(2 + d*x) ≤ d^2 := by
    have he : (6*d+21)*(2+d*(2/25)) ≤ d^2 := by
      nlinarith only [sq_nonneg (d-31), hd]
    exact le_trans (by gcongr) he
  have hE : 1 - d*x + (6*d+21)*x^2 ≤ exp (-(d*x)) := by
    refine le_trans ?_ (exp_rational_lower (show 0 ≤ d*x by positivity))
    apply add_le_add le_rfl
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)]
  have hE' : exp (-(d*x)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hprod : -c*x-d*x^2 ≤ -c*x*exp (-(d*x)) := by
    linarith only [mul_le_mul_of_nonneg_right
      (add_one_le_exp (-(d*x))) hx,
      mul_nonneg (mul_nonneg (show 0 ≤ 1+c by linarith) hx) (sub_nonneg.mpr hE')]
  apply normalized_profile _ _ hd hc
  rw [neg_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hF (exp_pos _).le)
  linarith only [hE, hprod, mul_le_mul_of_nonneg_right hE' (sq_nonneg x),
    mul_le_mul_of_nonneg_right hc' (sq_nonneg x)]

private theorem largeFactor_right (hs' : s ≤ 1) (hc' : c ≤ 4) (hx : 0 ≤ x) :
    1 - 4*x ≤ largeFactor s c x := by
  have hden : 1 ≤ 1 + (1-s)*x := by nlinarith
  unfold largeFactor
  apply sub_le_sub_left
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_right hc' hx, mul_le_mul_of_nonneg_left hden hx]

theorem largeProfile_right (hd : 31 < d) (hs' : s ≤ 1) (hc : -1 ≤ c) (hc' : c ≤ 4)
    (hx : 0 ≤ x) (hx' : x ≤ 1/4) : 0 ≤ largeProfile s d c x := by
  have hq := nodeQ_first_pos
  have hu := (largeU_bounds hd hc).1
  exact mul_nonneg (by positivity) ((show 0 ≤ 1 - 4*x by linarith).trans
    (largeFactor_right hs' hc' hx))

private theorem exponential_right (hd : 31 < d) (hx : 1/4 ≤ x) :
    exp (-d*x) * (x-1/4) ≤ 1 / (31 * 2205) := by
  have h₁ : 31*(x-1/4) ≤ exp (d*(x-1/4)) :=
    (show 31*(x-1/4) ≤ d*(x-1/4)+1 by nlinarith).trans (add_one_le_exp _)
  have h₂ : 2205 ≤ exp (d/4) := (by linarith : 2205 ≤ 63*(d+4)).trans (large_exponential hd)
  have h := mul_le_mul h₁ h₂ (by norm_num) (exp_pos _).le
  rw [← exp_add, show d*(x-1/4)+d/4 = d*x by ring] at h
  rw [neg_mul, exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos _)]
  linarith only [h]

theorem largeProfile_far_right (hd : 31 < d) (hs' : s ≤ 1) (hc : -1 ≤ c) (hc' : c ≤ 4)
    (hx : 1/4 ≤ x) : -(1/1000000) ≤ largeProfile s d c x := by
  have hq := nodeQ_first_pos
  obtain ⟨hu,hu'⟩ := largeU_bounds hd hc
  have h : nodeQ 1 * largeU d c * (exp (-d*x) * (x-1/4)) ≤
      1/3 * (1/30) * (1/(31*2205)) := by
    have hy : 0 ≤ x-1/4 := by linarith
    exact mul_le_mul (mul_le_mul nodeQ_first.le hu'.le hu.le (by norm_num))
      (exponential_right hd hx) (by positivity) (by norm_num)
  unfold largeProfile
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (largeFactor_right hs' hc' (by linarith))
    (by positivity))
  linarith only [h]

/-- All four intervals of the large-K envelope, uniformly in s and both signs. -/
theorem largeProfile_envelope {K : ℝ} (hK : 9 ≤ K) (hs : 0 < s) (hs' : s < 1)
    (hc : c = 4 ∨ c = -20*s/21) :
    let d := sigma K
    let H := largeProfile s d c
    (∀ x : ℝ, -1 ≤ x → x ≤ -1/4 → 3 * nodeQ 1 ≤ H x) ∧
    (∀ x : ℝ, -1/4 ≤ x → x ≤ 2/25 → nodeQ 1 * (largeU d c - x + 5*x^2) ≤ H x) ∧
    (∀ x : ℝ, 2/25 ≤ x → x ≤ 1/4 → 0 ≤ H x) ∧
    (∀ x : ℝ, 1/4 ≤ x → -(1/1000000) ≤ H x) := by
  have hd := sigma_large hK
  have hc₀ : -20*s/21 ≤ c := by rcases hc with hc|hc <;> linarith
  have hc₁ : -1 ≤ c := by linarith
  have hc₂ : c ≤ 4 := by rcases hc with hc|hc <;> linarith
  refine ⟨fun _ => largeProfile_far_left hd hs hs'.le hc₀ hc₂, ?_,
    fun _ hx => largeProfile_right hd hs'.le hc₁ hc₂ (by linarith),
    fun _ => largeProfile_far_right hd hs'.le hc₁ hc₂⟩
  intro x hx hx'
  rcases le_total x 0 with hn | hp
  · simpa only [neg_neg] using largeProfile_near_left hd hs.le hs'.le hc₁ hc₂
      (y := -x) (by linarith) (by linarith)
  · exact largeProfile_near_right hd hs.le hs'.le hc₁ hc₂ hp hx'

end
end TriangularVortexLattices.ExactCertificates
