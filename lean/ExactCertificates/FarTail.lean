module

public import ExactCertificates.FarProduct
public import ExactCertificates.Lift

/-!
# The Taylor estimate on the far half-line in §8

The rational bracket has poles only through 57. Its product with the
periodic factor therefore has exact double zeros at every node beyond
66. Subtracting this product from the exact residual allows Taylor's
theorem to use just the remaining curvature on the half-line.
-/

@[expose] public section
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real Set
namespace Far

def farNodes : Finset ℤ := insert 0 (finiteNodes.filter fun n => n ∉ coreNodes ∧ n ≤ 57)

theorem mem_farNodes {n : ℤ} :
    n ∈ farNodes ↔ n = 0 ∨ (n ∈ nodes ∧ n ∉ coreNodes ∧ n ≤ 57) := by
  rw [farNodes, Finset.mem_insert, Finset.mem_filter, mem_finiteNodes]
  grind

theorem farNode_le {n : ℤ} (hn : n ∈ farNodes) : (n:ℝ) ≤ 57 := by
  rw [mem_farNodes] at hn
  exact_mod_cast (show n ≤ 57 by rcases hn with rfl|⟨_,_,h⟩ <;> omega)

def bracket (b : ℝ) (c d : ℤ → ℝ) (t : ℝ) :=
  b + ∑ n ∈ farNodes, (c n / (t-n)^2 + d n / (t-n))

def reciprocalBracket (b : ℝ) (c d : ℤ → ℝ) (x : ℝ) :=
  b + ∑ n ∈ farNodes, (c n * (x / (1-n*x))^2 + d n * (x / (1-n*x)))

def bracketLoss (c d : ℤ → ℝ) :=
  ∑ n ∈ farNodes, (|c n| / (69-n)^2 + |d n| / (69-n))

def part (b : ℝ) (c d : ℤ → ℝ) := periodicProduct * bracket b c d

variable (b : ℝ) (c d : ℤ → ℝ)

theorem bracket_reciprocal {t : ℝ} (ht : 69 ≤ t) :
    bracket b c d t = reciprocalBracket b c d t⁻¹ := by
  unfold bracket reciprocalBracket
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hp : 0 < t := by linarith
  have hq : 0 < t-n := by linarith [farNode_le hn]
  have he : t⁻¹ / (1-n*t⁻¹) = (t-n)⁻¹ := by
    rw [show 1-n*t⁻¹ = (t-n)/t by field_simp]
    field_simp
  rw [he,inv_pow,div_eq_mul_inv,div_eq_mul_inv]

theorem bracket_lower {t : ℝ} (ht : 69 ≤ t) :
    b - bracketLoss c d ≤ bracket b c d t := by
  rw [bracket, bracketLoss, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro n hn
  have hp : 0 < 69-(n:ℝ) := by linarith [farNode_le hn]
  have hq : 69-(n:ℝ) ≤ t-n := by linarith
  have hr := hp.trans_le hq
  apply neg_le.mpr
  refine (neg_le_abs _).trans ((abs_add_le _ _).trans ?_)
  rw [abs_div,abs_div,abs_of_pos hr,abs_of_nonneg (sq_nonneg (t-(n:ℝ)))]
  exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hp _)
    (pow_le_pow_left₀ hp.le hq _)) (div_le_div_of_nonneg_left (abs_nonneg _) hp hq)


/-- Both ways to certify the rational bracket are valid over the entire half-line. -/
theorem bracket_certificate {B : ℝ}
    (h : B ≤ b - bracketLoss c d ∨
      ∀ x ∈ Icc (0:ℝ) (1/69), B ≤ reciprocalBracket b c d x) :
    ∀ t : ℝ, 69 ≤ t → B ≤ bracket b c d t := by
  intro t ht
  rcases h with h|h
  · exact h.trans (bracket_lower b c d ht)
  · rw [bracket_reciprocal b c d ht]
    have hp : 0 < t := by linarith
    exact h _ ⟨by positivity, by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) ht⟩

theorem bracket_smooth {t : ℝ} (ht : 66 ≤ t) : ContDiffAt ℝ 2 (bracket b c d) t := by
  unfold bracket
  apply contDiffAt_const.add
  apply ContDiffAt.sum
  intro n hn
  have he : t - n ≠ 0 := by linarith [farNode_le hn]
  fun_prop (disch := first | exact he | exact pow_ne_zero 2 he)

theorem part_smooth {t : ℝ} (ht : 66 ≤ t) : ContDiffAt ℝ 2 (part b c d) t :=
  (periodicProduct_smooth 2).contDiffAt.mul (bracket_smooth b c d ht)

theorem part_jets {n : ℤ} (hn : n ∈ nodes) (hn' : (66:ℝ) ≤ n) :
    part b c d n = 0 ∧ deriv (part b c d) n = 0 := by
  obtain ⟨hv,hd,_⟩ := periodicProduct_jets hn.2
  unfold part
  rw [Pi.mul_apply,deriv_mul ((periodicProduct_smooth 2).differentiable (by norm_num) _)
    ((bracket_smooth b c d hn').differentiableAt (by norm_num)),hd,hv]
  simp

theorem nearest {t : ℝ} (ht : 69 ≤ t) :
    ∃ n ∈ nodes, (66:ℝ) ≤ n ∧ integerDist nodes t = |t-n| := by
  obtain ⟨n,hn,he,_⟩ := nearest_node (by linarith : 0 ≤ t)
  have h := node_distance_le_three (by linarith : 0 ≤ t)
  rw [he,abs_le] at h
  exact ⟨n,hn,by linarith [h.2],he⟩

/-- The bound on the remainder only requires smoothness on the indicated ray. -/
theorem ray_taylor {F : ℝ → ℝ} {a n t L : ℝ}
    (hs : ∀ x : ℝ, a ≤ x → ContDiffAt ℝ 2 F x)
    (hd : deriv F n = 0)
    (hc : ∀ x : ℝ, a ≤ x → |iteratedDeriv 2 F x| / 2 ≤ L) (hn : a ≤ n) (ht : a ≤ t) :
    |F t - F n| ≤ L * (t-n)^2 := by
  rcases eq_or_ne n t with rfl | h
  · simp
  have hs' : ContDiffOn ℝ (1+1:ℕ) F (uIcc n t) :=
    fun x hx => (hs x ((le_min hn ht).trans hx.1)).contDiffWithinAt
  obtain ⟨u, hu, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h hs'
  have h₁ : ContDiffAt ℝ (1:ℕ) F n := (hs n hn).of_le (by norm_num)
  have h₂ := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) h₁ left_mem_uIcc
  rw [taylorWithinEval_succ, taylor_within_zero_eval, h₂, iteratedDeriv_one, hd,
    smul_zero, add_zero] at he
  have hu' : a ≤ u := (le_min hn ht).trans hu.1.le
  norm_num [Nat.factorial] at he
  rw [he, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (t-n)), abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_right (hc u hu') (sq_nonneg (t-n))]

variable {R : ℝ → ℝ} {L B : ℝ}

theorem remainder_estimate (hs : ∀ x : ℝ, 66 ≤ x → ContDiffAt ℝ 2 R x)
    (hz : ∀ n ∈ nodes, (66:ℝ) ≤ n → R n = 0 ∧ deriv R n = 0)
    (hc : ∀ x : ℝ, 66 ≤ x → |iteratedDeriv 2 (R - part b c d) x| / 2 ≤ L)
    {t : ℝ} (ht : 69 ≤ t) :
    |R t - part b c d t| ≤ L * integerDist nodes t ^ 2 := by
  obtain ⟨n,hn,hn',he⟩ := nearest ht
  obtain ⟨hv,hd⟩ := hz n hn hn'
  obtain ⟨hv',hd'⟩ := part_jets b c d hn hn'
  have hd₀ : deriv (R - part b c d) n = 0 := by
    rw [deriv_sub ((hs _ hn').differentiableAt (by norm_num))
      ((part_smooth b c d hn').differentiableAt (by norm_num)),hd,hd',sub_zero]
  have h := ray_taylor (F := R - part b c d)
    (fun x hx => (hs x hx).sub (part_smooth b c d hx)) hd₀ hc hn' (by linarith : 66 ≤ t)
  rw [Pi.sub_apply,Pi.sub_apply,hv,hv',sub_zero,sub_zero] at h
  rw [he,sq_abs]
  exact h

/-- The far margin is the bracket bound divided by twenty less the curvature cost. -/
theorem tail_bound (hs : ∀ x : ℝ, 66 ≤ x → ContDiffAt ℝ 2 R x)
    (hz : ∀ n ∈ nodes, (66:ℝ) ≤ n → R n = 0 ∧ deriv R n = 0)
    (hc : ∀ x : ℝ, 66 ≤ x → |iteratedDeriv 2 (R - part b c d) x| / 2 ≤ L)
    (hb : 0 ≤ B) (hl : ∀ x : ℝ, 69 ≤ x → B ≤ bracket b c d x) {t : ℝ} (ht : 69 ≤ t) :
    (B/20 - L) * integerDist nodes t ^ 2 ≤ R t := by
  have h := (abs_le.mp (remainder_estimate b c d hs hz hc ht)).1
  have hp := mul_le_mul (periodicProduct_far (by linarith : 36 ≤ t))
    (hl _ ht) hb (periodicProduct_nonneg t)
  rw [part,Pi.mul_apply] at h
  linarith only [h,hp]

end Far
end
end TriangularVortexLattices.ExactCertificates
