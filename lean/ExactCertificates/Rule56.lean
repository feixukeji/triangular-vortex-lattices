import ExactCertificates.RuleData
import ExactCertificates.Quadrature

/-!
# An explicit integration rule on the 30 subintervals of the frequency band

The nodes and weights are rational dyadics. The kernel checks their first
112 moments directly in the integers. Exact Gauss nodes are not required.
-/
noncomputable section
namespace TriangularVortexLattices.ExactCertificates.Quadrature
open Metric
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def scale : ℤ := 2^224
def X (i : ℕ) := abscissas[i]?.getD 0
def W (i : ℕ) := weights[i]?.getD 0
def x (i : ℕ) := (X i : ℝ) / scale
def w (i : ℕ) := (W i : ℝ) / scale
def powerSum (k : ℕ) : ℤ := ∑ i ∈ Finset.range 56, W i * X i ^ k
def delta (k : ℕ) : ℤ :=
  ((k:ℤ) + 1)*powerSum k - (1-(-1:ℤ)^(k+1))*scale^(k+1)

theorem integer_nodes : ∀ i : Fin 56, |X i| ≤ scale ∧ 0 < W i := by decide +kernel
theorem integer_total : 100 * (∑ i ∈ Finset.range 56, |W i|) ≤ 201 * scale := by decide +kernel
theorem integer_moments : ∀ k : Fin 112,
    2^180 * |delta k| ≤ ((k.val:ℤ)+1)*scale^(k.val+1) := by decide +kernel

lemma scale_pos : (0:ℝ) < scale := by norm_num [scale]

theorem node_bound (i : ℕ) (hi : i < 56) : |x i| ≤ 1 := by
  rw [x, abs_div, abs_of_pos scale_pos,div_le_one scale_pos]
  exact_mod_cast (integer_nodes ⟨i,hi⟩).1

theorem weight_pos (i : ℕ) (hi : i < 56) : 0 < w i :=
  div_pos (by exact_mod_cast (integer_nodes ⟨i,hi⟩).2) scale_pos

theorem total_bound : (∑ i ∈ Finset.range 56, |w i|) ≤ 201/100 := by
  have h := Int.cast_le (R := ℝ) |>.mpr integer_total
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_abs] at h
  simp only [w,abs_div, abs_of_pos scale_pos,← Finset.sum_div]
  rw [div_le_iff₀ scale_pos]
  linarith

theorem moment_bound (k : ℕ) (hk : k < 112) :
    |∑ i ∈ Finset.range 56, w i * x i ^ k - ∫ y in (-1:ℝ)..1, y ^ k| ≤ 1/2^180 := by
  have hp := scale_pos
  have he : (∑ i ∈ Finset.range 56, w i * x i ^ k) =
      (powerSum k : ℝ) / (scale:ℝ)^(k+1) := by
    simp only [w,x,powerSum,Int.cast_sum,Int.cast_mul,Int.cast_pow, div_pow,
      div_mul_div_comm,← Finset.sum_div,pow_succ']
  have hh : (2:ℝ)^180 * |(delta k : ℝ)| ≤ (k+1 : ℝ)*(scale:ℝ)^(k+1) := by
    exact_mod_cast integer_moments ⟨k,hk⟩
  have eq : (∑ i ∈ Finset.range 56, w i * x i ^ k) - (∫ y in (-1:ℝ)..1, y ^ k) =
      (delta k : ℝ) / ((k+1:ℝ)*(scale:ℝ)^(k+1)) := by
    rw [he, integral_pow, one_pow, delta]
    push_cast
    field_simp
    <;> ring
  rw [eq,abs_div,abs_of_pos (show (0:ℝ) < (k+1:ℝ)*(scale:ℝ)^(k+1) by positivity),div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,mul_comm]
  exact hh

/-- The half-length is 1/72. Each disk has radius 1/36. -/
theorem panel {f : ℂ → ℂ} {c M : ℝ}
    (hf : ∀ t ∈ closedBall (c : ℂ) (1/36), DifferentiableAt ℂ f t)
    (hM : ∀ t ∈ closedBall (c : ℂ) (1/36), ‖f t‖ ≤ M) :
    ‖(∫ t in c - 1/72..c + 1/72, f t) -
        ∑ i ∈ Finset.range 56, ((1/72 * w i : ℝ) : ℂ) * f ((c + 1/72 * x i : ℝ) : ℂ)‖ ≤
      M / 10^34 := by
  have hm := (norm_nonneg _).trans (hM c (mem_closedBall_self (by norm_num)))
  refine (quad_error (r := 1/72) (by norm_num) (by norm_num) hf hM x w node_bound moment_bound).trans ?_
  have hb : (∑ k ∈ Finset.range 112, ((1/72:ℝ)/(1/36)) ^ k) ≤ 112 := by
    refine (Finset.sum_le_sum (fun k (_ : k ∈ Finset.range 112) =>
      pow_le_one₀ (by norm_num : (0:ℝ) ≤ (1/72)/(1/36)) (by norm_num) (n := k))).trans ?_
    simp
  have h : (2 + ∑ i ∈ Finset.range 56, |w i|) * (((1/72:ℝ)/(1/36)) ^ 112 / (1 - (1/72)/(1/36))) +
      1/2^180 * ∑ k ∈ Finset.range 112, ((1/72:ℝ)/(1/36)) ^ k ≤ 72 / 10^34 := by
    norm_num at hb ⊢
    linarith [total_bound]
  linarith only [mul_le_mul_of_nonneg_left h hm]

end TriangularVortexLattices.ExactCertificates.Quadrature
