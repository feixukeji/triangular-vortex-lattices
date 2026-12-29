import ExactIntegration.TableTail

/-!
# Geometric factors and shell intervals for Table 1

Evaluate each Gaussian base via a fourth power at an argument below
one. Only the positive exponential series and its explicit upper
remainder are needed.
-/

noncomputable section
open SQ Real Set
namespace Vortex.SingleTable
open SquareBounds SquareBounds.Shape

theorem d_tight : 1.154700538379251529 ≤ d ∧ d ≤ 1.154700538379251530 := by
  have he : d^2 = 4/3 := by rw [d,div_pow,triBeta_sq]; norm_num
  constructor <;> nlinarith [d_pos]

private theorem base_four (B : Shape) : base B = 1 / exp (π * step B / 4)^4 := by
  rw [base,exp_neg,one_div,← exp_nat_mul]
  norm_num
  ring

private theorem base_tight (B : Shape) {l u L H : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hl : l ≤ π * step B / 4) (hh : π * step B / 4 ≤ u)
    (h₁ : L * ((∑ i ∈ Finset.range 22, u^i / i.factorial) +
        u^22 * (22 + 1) / ((Nat.factorial 22 : ℝ) * 22))^4 ≤ 1)
    (h₂ : 1 ≤ H * (∑ i ∈ Finset.range 22, l^i / i.factorial)^4)
    (hl' : 0 ≤ l) :
    L ≤ base B ∧ base B ≤ H := by
  rw [base_four,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (exp_pos _).le ((exp_le_exp.mpr hh).trans ?_) 4) hL) h₁
    simpa using exp_bound' hu hu' (n := 22) (by decide)
  · refine h₂.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((sum_le_exp_of_nonneg hl' _).trans
        (exp_le_exp.mpr hl)) _) hH)

set_option maxHeartbeats 1800000 in
theorem base_square_tight :
    0.043213918263772249 ≤ base square ∧ base square ≤ 0.043213918263772251 := by
  apply base_tight square (l := 0.785398163397448309) (u := 0.785398163397448310)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [step]; linarith [pi_gt_d20]
  · rw [step]; linarith [pi_lt_d20]
  · norm_num [Finset.sum_range_succ,Nat.factorial]
  · norm_num [Finset.sum_range_succ,Nat.factorial]
  · norm_num

set_option maxHeartbeats 1800000 in
theorem base_triangle_tight :
    0.026579933476419489 ≤ base triangle ∧ base triangle ≤ 0.026579933476419491 := by
  apply base_tight triangle (l := 0.906899682117108924) (u := 0.906899682117108927)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [step]; nlinarith [pi_gt_d20,d_tight.1]
  · rw [step]; nlinarith [pi_lt_d20,d_tight.2,d_pos]
  · norm_num [Finset.sum_range_succ,Nat.factorial]
  · norm_num [Finset.sum_range_succ,Nat.factorial]
  · norm_num

structure InRange (x : ℝ) (p : ℝ × ℝ) : Prop where
  nonneg : 0 ≤ p.1
  lower : p.1 ≤ x
  upper : x ≤ p.2

theorem InRange.self_nonneg {x : ℝ} {p : ℝ × ℝ} (h : InRange x p) : 0 ≤ x :=
  h.nonneg.trans h.lower

theorem InRange.upper_nonneg {x : ℝ} {p : ℝ × ℝ} (h : InRange x p) : 0 ≤ p.2 :=
  h.self_nonneg.trans h.upper

theorem InRange.mul_pow {x y : ℝ} {p q : ℝ × ℝ} (hp : InRange x p) (hq : InRange y q)
    (n : ℕ) : InRange (x * y^n) (p.1*q.1^n,p.2*q.2^n) :=
  ⟨mul_nonneg hp.nonneg (pow_nonneg hq.nonneg _),
    mul_le_mul hp.lower (pow_le_pow_left₀ hq.nonneg hq.lower n)
      (pow_nonneg hq.nonneg _) hp.self_nonneg,
    mul_le_mul hp.upper (pow_le_pow_left₀ hq.self_nonneg hq.upper n)
      (pow_nonneg hq.self_nonneg _) hp.upper_nonneg⟩

private theorem sq_base :
    InRange (base square) (0.043213918263772249,0.043213918263772251) :=
  ⟨by norm_num,base_square_tight.1,base_square_tight.2⟩

private theorem tri_base :
    InRange (base triangle) (0.026579933476419489,0.026579933476419491) :=
  ⟨by norm_num,base_triangle_tight.1,base_triangle_tight.2⟩

theorem sq_bounds {f : ℝ → ℝ} (hf : Bounded f)
    {a b c e g h i j : ℝ × ℝ}
    (ha : InRange (f 1) a) (hb : InRange (f 2) b) (hc : InRange (f 4) c) (he : InRange (f 5) e)
    (hg : InRange (f 8) g) (hh : InRange (f 9) h) (hi : InRange (f 10) i) (hj : InRange (f 13) j) :
    sqHead 0.043213918263772249 a.1 b.1 c.1 e.1 g.1 h.1 i.1 j.1 ≤ sumG square f - f 0 ∧
    sumG square f - f 0 ≤
      sqHead 0.043213918263772251 a.2 b.2 c.2 e.2 g.2 h.2 i.2 j.2 + 0.000000000000003 := by
  obtain ⟨hl,hu⟩ := sq_enclosure hf
  obtain ⟨_,la,ua⟩ := ha.mul_pow sq_base 1
  obtain ⟨_,lb,ub⟩ := hb.mul_pow sq_base 2
  obtain ⟨_,lc,uc⟩ := hc.mul_pow sq_base 4
  obtain ⟨_,le,ue⟩ := he.mul_pow sq_base 5
  obtain ⟨_,lg,ug⟩ := hg.mul_pow sq_base 8
  obtain ⟨_,lh,uh⟩ := hh.mul_pow sq_base 9
  obtain ⟨_,li,ui⟩ := hi.mul_pow sq_base 10
  obtain ⟨_,lj,uj⟩ := hj.mul_pow sq_base 13
  simp only [pow_one,sqHead] at *
  constructor
  · linarith only [hl,la,lb,lc,le,lg,lh,li,lj]
  · linarith only [hu,ua,ub,uc,ue,ug,uh,ui,uj]

theorem tri_bounds {f : ℝ → ℝ} (hf : Bounded f)
    {a b c e g h i : ℝ × ℝ}
    (ha : InRange (f d) a) (hb : InRange (f (d*3)) b) (hc : InRange (f (d*4)) c)
    (he : InRange (f (d*7)) e) (hg : InRange (f (d*9)) g)
    (hh : InRange (f (d*12)) h) (hi : InRange (f (d*13)) i) :
    triHead 0.026579933476419489 a.1 b.1 c.1 e.1 g.1 h.1 i.1 ≤ sumG triangle f - f 0 ∧
    sumG triangle f - f 0 ≤
      triHead 0.026579933476419491 a.2 b.2 c.2 e.2 g.2 h.2 i.2 + 0.000000000000003 := by
  obtain ⟨hl,hu⟩ := tri_enclosure hf
  obtain ⟨_,la,ua⟩ := ha.mul_pow tri_base 1
  obtain ⟨_,lb,ub⟩ := hb.mul_pow tri_base 3
  obtain ⟨_,lc,uc⟩ := hc.mul_pow tri_base 4
  obtain ⟨_,le,ue⟩ := he.mul_pow tri_base 7
  obtain ⟨_,lg,ug⟩ := hg.mul_pow tri_base 9
  obtain ⟨_,lh,uh⟩ := hh.mul_pow tri_base 12
  obtain ⟨_,li,ui⟩ := hi.mul_pow tri_base 13
  simp only [pow_one,triHead] at *
  constructor
  · linarith only [hl,la,lb,lc,le,lg,lh,li]
  · linarith only [hu,ua,ub,uc,ue,ug,uh,ui]

end Vortex.SingleTable
