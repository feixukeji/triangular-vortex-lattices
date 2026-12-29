import ExactIntegration.Thickness
import ExactIntegration.SquareNumerics

/-!
# Certified dipolar multipliers at the second crossing

The degree of each polynomial is chosen for its radius. The differential
inequalities are the ones used at the first critical thickness. A scaled
multiplier is compared with two thirds, so the sign of the lattice
difference is exactly the sign needed for the second crossing.
-/

noncomputable section

open Real Set

namespace Vortex.SquareBounds

def amplitude (x : ℝ) := x * (√π * erfcx x) - 2/3

def signal (a x : ℝ) := amplitude (a * √x)

theorem amplitude_mono : MonotoneOn amplitude (Ici 0) := by
  have h (x : ℝ) : amplitude x = √π * F 1 x - 2/3 := by
    rw [amplitude,F,one_mul]
    ring
  intro x hx y hy hxy
  rw [h,h]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    ((F_strictMonoOn 1).monotoneOn hx hy hxy) (sqrt_nonneg _)) _

theorem amplitude_bound {x : ℝ} (hx : 0 ≤ x) : |amplitude x| ≤ 2/3 := by
  have h : amplitude x = √π * F 1 x - 2/3 := by rw [amplitude,F,one_mul]; ring
  have h₁ := mul_nonneg (sqrt_nonneg π) (F_nonneg (a := 1) hx)
  have h₂ := F_lt_inv one_pos hx
  rw [mul_one,lt_div_iff₀ (by positivity)] at h₂
  rw [h,abs_le]
  constructor <;> linarith

private theorem sqrt_pi_tight :
    1.77245385090551 < √π ∧ √π < 1.77245385090552 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d20]
  · nlinarith [Real.sq_sqrt Real.pi_pos.le,Real.pi_lt_d20]

private theorem evenSum_nonneg (n : ℕ) (x : ℝ) : 0 ≤ evenSum n x := by
  have he : ∀ j, 0 ≤ evenCoeff j := by
    intro j
    induction j with
    | zero => norm_num [evenCoeff]
    | succ j ih => rw [evenCoeff]; positivity
  induction n with
  | zero => norm_num [evenSum]
  | succ n ih =>
    rw [evenSum]
    exact add_nonneg ih (mul_nonneg (he _) (Even.pow_nonneg (even_two_mul _) _))

private theorem amp_lower {n : ℕ} (hn : oddCoeff n * 3 ≤ √π * evenCoeff n)
    {x q : ℝ} (hx : x ∈ Icc 0 3)
    (he : q ≤ x * (1.77245385090551 * evenSum n x - oddSum n x) - 2/3) :
    q ≤ amplitude x := by
  exact he.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
    ((sub_le_sub_right (mul_le_mul_of_nonneg_right sqrt_pi_tight.1.le
      (evenSum_nonneg n x)) _).trans (Y_lower_at n hn hx)) hx.1) _)

private theorem amp_upper {n : ℕ} (hn : √π * 3 * evenCoeff (n+1) ≤ oddCoeff n)
    {x q : ℝ} (hx : x ∈ Icc 0 3)
    (he : x * (1.77245385090552 * evenSum (n+1) x - oddSum n x) - 2/3 ≤ q) :
    amplitude x ≤ q := by
  exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
    ((Y_upper_at n hn hx).trans (sub_le_sub_right
      (mul_le_mul_of_nonneg_right sqrt_pi_tight.2.le (evenSum_nonneg _ x)) _)) hx.1) _) he

private theorem lower_17 : oddCoeff 17 * 3 ≤ √π * evenCoeff 17 := by
  norm_num [evenCoeff,oddCoeff]
  linarith [sqrt_pi_tight.1]

private theorem upper_17 : √π * 3 * evenCoeff (17+1) ≤ oddCoeff 17 := by
  norm_num [evenCoeff,oddCoeff]
  linarith [sqrt_pi_tight.2]

private theorem lower_21 : oddCoeff 21 * 3 ≤ √π * evenCoeff 21 := by
  norm_num [evenCoeff,oddCoeff]
  linarith [sqrt_pi_tight.1]

private theorem upper_21 : √π * 3 * evenCoeff (21+1) ≤ oddCoeff 21 := by
  norm_num [evenCoeff,oddCoeff]
  linarith [sqrt_pi_tight.2]

private theorem lower_29 : oddCoeff 29 * 3 ≤ √π * evenCoeff 29 := by
  norm_num [evenCoeff,oddCoeff]
  linarith [sqrt_pi_tight.1]

private theorem upper_29 : √π * 3 * evenCoeff (29+1) ≤ oddCoeff 29 := by
  norm_num [evenCoeff,oddCoeff]
  linarith [sqrt_pi_tight.2]

set_option maxHeartbeats 3000000

theorem left_sq_1 : signal 1.084443861 1 ≤ 0.11288530105 := by
  have he : amplitude 1.084443861000 ≤ 0.11288530105 := by
    exact amp_upper upper_17 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine le_trans ?_ he
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem left_sq_2 : signal 1.084443861 2 ≤ 0.19276890938 := by
  have he : amplitude 1.533635215859 ≤ 0.19276890938 := by
    exact amp_upper upper_21 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine le_trans ?_ he
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem left_sq_4 : signal 1.084443861 4 ≤ 0.25011518300 := by
  have he : amplitude 2.168887722000 ≤ 0.25011518300 := by
    exact amp_upper upper_29 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine le_trans ?_ he
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem left_sq_5 : signal 1.084443861 5 ≤ 0.26400092431 := by
  have he : amplitude 2.424890190979 ≤ 0.26400092431 := by
    exact amp_upper upper_29 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine le_trans ?_ he
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem left_tri_1 : 0.13123176873 ≤ signal 1.084443861 d := by
  have he : 0.13123176873 ≤ amplitude 1.165310765780 := by
    exact amp_lower lower_17 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine he.trans ?_
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  have hd := d_pos
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  linarith [d_enclosure.1]

theorem left_tri_3 : 0.24003531857 ≤ signal 1.084443861 (d*3) := by
  have he : 0.24003531857 ≤ amplitude 2.018377452939 := by
    exact amp_lower lower_29 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine he.trans ?_
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  have hd := d_pos
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  linarith [d_enclosure.1]

theorem left_tri_4 : 0.25930228097 ≤ signal 1.084443861 (d*4) := by
  have he : 0.25930228097 ≤ amplitude 2.330621531561 := by
    exact amp_lower lower_29 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine he.trans ?_
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  have hd := d_pos
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  linarith [d_enclosure.1]

theorem right_sq_1 : 0.11288531741 ≤ signal 1.084443929 1 := by
  have he : 0.11288531741 ≤ amplitude 1.084443929000 := by
    exact amp_lower lower_17 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine he.trans ?_
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem right_sq_2 : 0.19276892179 ≤ signal 1.084443929 2 := by
  have he : 0.19276892179 ≤ amplitude 1.533635312024 := by
    exact amp_lower lower_21 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine he.trans ?_
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem right_sq_4 : 0.25011519138 ≤ signal 1.084443929 4 := by
  have he : 0.25011519138 ≤ amplitude 2.168887858000 := by
    exact amp_lower lower_29 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine he.trans ?_
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem right_sq_5 : 0.26400092957 ≤ signal 1.084443929 5 := by
  have he : 0.26400092957 ≤ amplitude 2.424890343030 := by
    exact amp_lower lower_29 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine he.trans ?_
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem right_tri_1 : signal 1.084443929 d ≤ 0.13123178436 := by
  have he : amplitude 1.165310838853 ≤ 0.13123178436 := by
    exact amp_upper upper_17 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine le_trans ?_ he
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  have hd := d_pos
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  linarith [d_enclosure.2]

theorem right_tri_3 : signal 1.084443929 (d*3) ≤ 0.24003532778 := by
  have he : amplitude 2.018377579504 ≤ 0.24003532778 := by
    exact amp_upper upper_29 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine le_trans ?_ he
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  have hd := d_pos
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  linarith [d_enclosure.2]

theorem right_tri_4 : signal 1.084443929 (d*4) ≤ 0.25930228879 := by
  have he : amplitude 2.330621677705 ≤ 0.25930228879 := by
    exact amp_upper upper_29 (by constructor <;> norm_num)
      (by norm_num [evenSum,oddSum,evenCoeff,oddCoeff])
  refine le_trans ?_ he
  rw [signal]
  apply amplitude_mono (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
  have hd := d_pos
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  linarith [d_enclosure.2]

end Vortex.SquareBounds

