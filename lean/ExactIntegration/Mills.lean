module

public import ExactIntegration.Kernel

/-!
# Rational enclosures for the scaled complementary error function

The Gaussian moments on the positive half-line are strictly positive.
Integrating their derivatives gives a continued fraction for x√π erfcx x.
Terminating two levels at a time gives simultaneous rational upper and
lower bounds with no truncation assumption.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Vortex.Mills

private def kernel (x : ℝ) (j : ℕ) (y : ℝ) := y^j * exp (-(y^2) - 2*x*y)
private def I (x : ℝ) (j : ℕ) := ∫ y in Ioi (0:ℝ), kernel x j y

private theorem integrable_kernel {x : ℝ} (hx : 0 < x) (j : ℕ) :
    IntegrableOn (kernel x j) (Ioi 0) := by
  have h : IntegrableOn (fun y : ℝ => y^j * exp (-(y^2))) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_sq (show (0:ℝ) < 1 from one_pos)
      (show (-1:ℝ) < (j:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j])
  refine h.mono' (by unfold kernel; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' := mem_Ioi.mp hy
  rw [kernel,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _ (by positivity)))
    (by positivity)

private theorem I_pos {x : ℝ} (hx : 0 < x) (j : ℕ) : 0 < I x j := by
  have hp (y : ℝ) (hy : 0 < y) : 0 < kernel x j y := by unfold kernel; positivity
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] kernel x j := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (hp y hy).le
  rw [I,setIntegral_pos_iff_support_of_nonneg_ae hn (integrable_kernel hx j),
    inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support (kernel x j) from
      fun y hy => (hp y hy).ne'),Real.volume_Ioi]
  exact ENNReal.zero_lt_top

private theorem tendsto_kernel {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Tendsto (kernel x j) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    unfold kernel
    positivity
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
    have hy' := one_pos.trans hy
    unfold kernel
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    nlinarith [mul_pos hx hy']

private theorem kernel_deriv (x y : ℝ) (j : ℕ) :
    HasDerivAt (kernel x j) ((j:ℝ) * kernel x (j-1) y -
      2 * x * kernel x j y - 2 * kernel x (j+1) y) y := by
  have h := ((((hasDerivAt_id' y).pow 2).neg).fun_sub
    ((hasDerivAt_id' y).const_mul (2*x))).exp
  convert ((hasDerivAt_id' y).pow j).fun_mul h using 1
  · rfl
  unfold kernel
  simp only [Pi.neg_apply,Pi.pow_apply,pow_succ y j,Nat.reduceSub,Nat.cast_ofNat,pow_one]
  ring

private theorem I_identity {x : ℝ} (hx : 0 < x) (j : ℕ) :
    (j:ℝ)*I x (j-1) - 2*x*I x j - 2*I x (j+1) = 0 - kernel x j 0 := by
  have hi := (integrable_kernel hx (j-1)).const_mul (j:ℝ)
  have hj := (integrable_kernel hx j).const_mul (2*x)
  have hk := (integrable_kernel hx (j+1)).const_mul 2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (m := (0:ℝ))
    (fun y _ => kernel_deriv x y j) ((hi.sub' hj).sub' hk) (tendsto_kernel hx j)
  rwa [integral_sub (hi.sub' hj) hk,integral_sub hi hj,integral_const_mul,
    integral_const_mul,integral_const_mul] at h

private def ratio (x : ℝ) (j : ℕ) := I x (j+1) / (x * I x j)

private theorem ratio_pos {x : ℝ} (hx : 0 < x) (j : ℕ) : 0 < ratio x j :=
  div_pos (I_pos hx _) (mul_pos hx (I_pos hx _))

def step (z : ℝ) (j : ℕ) (r : ℝ) := (j+1:ℝ) / (2*z*(1+r))

private theorem ratio_eq {x : ℝ} (hx : 0 < x) (j : ℕ) :
    ratio x j = step (x^2) j (ratio x (j+1)) := by
  have h := I_identity hx (j+1)
  simp only [Nat.cast_succ,Nat.add_sub_cancel,kernel,zero_pow (Nat.succ_ne_zero _),zero_mul,
    sub_zero] at h
  have hp := I_pos hx j
  have hq := I_pos hx (j+1)
  have hr := I_pos hx (j+1+1)
  unfold ratio step
  field_simp
  linarith

def response (x : ℝ) := x * (√π * erfcx x)

private theorem response_eq {x : ℝ} (hx : 0 < x) :
    response x = 1 / (1 + ratio x 0) := by
  have h := I_identity hx 0
  norm_num [kernel] at h
  have he : response x = 2*x*I x 0 := by
    rw [response,erfcx,I]
    simp only [kernel,pow_zero,one_mul]
    field_simp
  have hp := I_pos hx 0
  have hq := I_pos hx 1
  rw [he,ratio]
  norm_num
  field_simp
  linarith

def lower (z : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, j => step z j (step z (j+1) (lower z n (j+2)))

def high (z : ℝ) (n : ℕ) := 1 / (1 + lower z n 0)
def low (z : ℝ) (n : ℕ) := 1 / (1 + step z 0 (lower z n 1))

private theorem step_anti {z r s : ℝ} (hz : 0 < z) (j : ℕ) (hr : 0 ≤ r) (h : r ≤ s) :
    step z j s ≤ step z j r := by
  unfold step
  gcongr

private theorem lower_le {x : ℝ} (hx : 0 < x) (n j : ℕ) :
    0 ≤ lower (x^2) n j ∧ lower (x^2) n j ≤ ratio x j := by
  induction n generalizing j with
  | zero => exact ⟨le_rfl,(ratio_pos hx _).le⟩
  | succ n ih =>
    obtain ⟨hl,hh⟩ := ih (j+2)
    rw [lower]
    refine ⟨by unfold step; positivity,?_⟩
    rw [ratio_eq hx j,ratio_eq hx (j+1)]
    exact step_anti (by positivity) _ (by unfold step; have := ratio_pos hx (j+2); positivity)
      (step_anti (by positivity) _ hl hh)

theorem response_bounds {x : ℝ} (hx : 0 < x) (n : ℕ) :
    low (x^2) n ≤ response x ∧ response x ≤ high (x^2) n := by
  rw [response_eq hx,low,high]
  have h := lower_le hx n 1
  have h' := lower_le hx n 0
  constructor
  · refine one_div_le_one_div_of_le (add_pos one_pos (ratio_pos hx 0)) ?_
    rw [ratio_eq hx 0]
    exact add_le_add le_rfl (step_anti (by positivity) _ h.1 h.2)
  · exact one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg one_pos h'.1)
      (add_le_add le_rfl h'.2)

theorem response_mono : MonotoneOn response (Ici 0) := by
  have h (x : ℝ) : response x = √π * F 1 x := by
    rw [response,F,one_mul]; ring
  intro x hx y hy hxy
  rw [h,h]
  exact mul_le_mul_of_nonneg_left ((F_strictMonoOn 1).monotoneOn hx hy hxy) (sqrt_nonneg _)

theorem upper_of_sq_le {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (h : x^2 ≤ z) (n : ℕ) :
    response x ≤ high z n := by
  have he := (response_bounds (Real.sqrt_pos.mpr hz) n).2
  rw [Real.sq_sqrt hz.le] at he
  exact (response_mono hx (sqrt_nonneg _) ((Real.le_sqrt hx hz.le).mpr h)).trans he

theorem lower_of_le_sq {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (h : z ≤ x^2) (n : ℕ) :
    low z n ≤ response x := by
  have he := (response_bounds (Real.sqrt_pos.mpr hz) n).1
  rw [Real.sq_sqrt hz.le] at he
  exact he.trans (response_mono (sqrt_nonneg _) hx ((Real.sqrt_le_iff).mpr ⟨hx,h⟩))

end Vortex.Mills
end
