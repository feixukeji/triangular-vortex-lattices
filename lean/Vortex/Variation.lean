import Vortex.Scaling

/-!
# A uniform bound for the variation of the Gaussian Poisson error

The relative width parameter p is u/(2π+u). The factor p in the estimate
is needed at zero thickness because the density alone is singular at zero.
-/
open SQ SQ.Torus
open scoped Real
noncomputable section
namespace Vortex
set_option maxHeartbeats 500000

lemma scaled_difference_term {s t x : ℝ} (hs : 0 < s) (hst : s ≤ t) (hx : 0 ≤ x) :
    s * (G s x - G t x) ≤ 2 * (t - s) * G (s / 2) x := by
  have he : G t x = Real.exp (-(π * (t - s) * x)) * G s x := by
    unfold G
    rw [← Real.exp_add]
    congr 1
    ring
  have hd : 1 - Real.exp (-(π * (t - s) * x)) ≤ π * (t - s) * x := by
    linarith [Real.add_one_le_exp (-(π * (t - s) * x))]
  have h : s * π * (x * G s x) ≤ 2 * G (s / 2) x := by
    refine (mul_le_mul_of_nonneg_left (mul_G_bound hs hx) (by positivity : 0 ≤ s * π)).trans_eq ?_
    have hp := Real.pi_pos
    field_simp
  rw [he]
  calc
    _ = s * ((1 - Real.exp (-(π * (t - s) * x))) * G s x) := by ring
    _ ≤ s * (π * (t - s) * x * G s x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (G_pos _ _).le) hs.le
    _ = (t - s) * (s * π * (x * G s x)) := by ring
    _ ≤ (t - s) * (2 * G (s / 2) x) := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hst)
    _ = _ := by ring

lemma scaled_difference (S : Torus) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    s * (theta S (G s) - theta S (G t)) ≤ 2 * (t - s) * (theta S (G (s / 2)) - 1) := by
  let b := fun k : Label => if k = 0 then 0 else G (s / 2) (sk S k)
  have hb : Summable b := by
    apply Summable.of_nonneg_of_le _ _ (summable_G S (half_pos hs))
    · intro k; unfold b; split <;> first | exact le_rfl | exact (G_pos _ _).le
    · intro k; unfold b; split <;> first | exact le_rfl | exact (G_pos _ _).le
  rw [theta_tail S (half_pos hs), theta, theta,
    ← (summable_G S hs).tsum_sub (summable_G S (hs.trans_le hst)), ← tsum_mul_left, ← tsum_mul_left]
  apply (((summable_G S hs).sub (summable_G S (hs.trans_le hst))).mul_left s).tsum_le_tsum _
    (hb.mul_left (2 * (t - s)))
  intro k
  by_cases hk : k = 0
  · simp [hk,b]
  · simpa [b,hk] using scaled_difference_term hs hst (sk_nonneg S k)

lemma scaled_difference_control {s t p X Y Z C : ℝ} (ht : 0 < t) (hs : 0 < s)
    (h : s = (1 - p) * t) (hp : 0 ≤ p) (hC : 0 < C)
    (hx : 0 ≤ s * X) (hy : 0 ≤ t * Y) (hxy : Y ≤ X)
    (h₁ : s * X ≤ C) (h₂ : t * Y ≤ C) (h₃ : s / 2 * Z ≤ C)
    (hd : s * (X - Y) ≤ 2 * (t - s) * Z) :
    |t * Y - s * X| ≤ 8 * C * p := by
  rw [abs_le]
  have hdt : t - s = p * t := by linarith
  have hpC := mul_nonneg hC.le hp
  by_cases hhalf : 1 / 2 ≤ p
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left hhalf hC.le]
  have ht2 : t ≤ 2 * s := by nlinarith
  have hd' : 2 * (t - s) * Z ≤ 8 * C * p := by
    by_cases hz : 0 ≤ Z
    · have hh := mul_le_mul_of_nonneg_right ht2 hz
      rw [hdt]
      nlinarith [mul_le_mul_of_nonneg_right (show 2 * (t * Z) ≤ 8 * C by linarith) hp]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by rw [hdt]; positivity) (le_of_not_ge hz)).trans
        (by positivity)
  have hy' : 0 ≤ Y := nonneg_of_mul_nonneg_right hy ht
  have hs' : s ≤ t := by nlinarith
  have hm : (t-s)*Y ≤ C*p := by
    rw [hdt]
    nlinarith [mul_le_mul_of_nonneg_right h₂ hp]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hxy hs.le, mul_le_mul_of_nonneg_right hs' hy']

theorem gaussianError_variation (S : Torus) {C : ℝ} (hC : 0 < C)
    (hB : ∀ t, 0 < t → gaussianError S t ≤ C) {s t p : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hp : 0 ≤ p) (he : s = (1 - p) * t) :
    |gaussianError S t - gaussianError S s| ≤ 8 * C * p := by
  have hst : s ≤ t := by nlinarith
  have hm : theta S (G t) ≤ theta S (G s) :=
    (summable_G S ht).tsum_le_tsum (fun k => G_anti (sk_nonneg S k) hst) (summable_G S hs)
  exact scaled_difference_control (Z := theta S (G (s / 2)) - 1) ht hs he hp hC
    (gaussianError_nonneg S hs) (gaussianError_nonneg S ht) (sub_le_sub_right hm 1)
    (hB s hs) (hB t ht) (hB _ (half_pos hs)) (by simpa using scaled_difference S hs hst)

end Vortex
