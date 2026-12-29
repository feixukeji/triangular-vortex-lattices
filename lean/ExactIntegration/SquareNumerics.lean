import ExactIntegration.SquareSeries
import ExactIntegration.SquarePolynomial

/-!
# Exact numerical bounds on the first six shells

Only the two elementary exponential bases need numerical enclosures.
A finite exponential series and an explicit error bound suffice. The
subsequent estimates use exact rational arithmetic.
-/

noncomputable section
open SQ SQ.Torus Real Set
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates
namespace Vortex.SquareBounds

open Shape

theorem beta_enclosure : 0.8660254 ≤ beta ∧ beta ≤ 0.8660255 := by
  have h : beta ^ 2 = 3/4 := triBeta_sq
  constructor <;> nlinarith [beta_pos]

theorem v_enclosure : 0.1378 ≤ v := by
  rw [v,le_div_iff₀ (by positivity)]
  linarith [pi_lt_d4,beta_enclosure.1]

private theorem exp_precise : 2.718281828459045 ≤ exp 1 ∧ exp 1 ≤ 2.718281828459046 := by
  obtain ⟨hl,hh⟩ := abs_le.mp Real.exp_one_near_20
  constructor <;> linarith

theorem d_enclosure : 1.15470053837925 ≤ d ∧ d ≤ 1.15470053837926 := by
  have h : d ^ 2 = 4/3 := by rw [d,div_pow,triBeta_sq]; norm_num
  constructor <;> nlinarith [d_pos]

theorem base_pos (B : Shape) : 0 < base B := exp_pos _

private theorem base_lower (B : Shape) {u c : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hc : 0 ≤ c) (h : π * step B ≤ 3 + u)
    (hx : c * (2.718281828459046 ^ 3 * ((∑ i ∈ Finset.range 16, u^i / i.factorial) +
      u^16 * (16 + 1) / ((Nat.factorial 16 : ℝ) * 16))) ≤ 1) : c ≤ base B := by
  rw [base, exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) hx
  have h₃ : exp 3 ≤ 2.718281828459046 ^ 3 := by
    simpa only [exp_one_pow,Nat.cast_ofNat] using
      pow_le_pow_left₀ (exp_pos _).le exp_precise.2 3
  apply (exp_le_exp.mpr h).trans
  rw [exp_add]
  exact mul_le_mul h₃ (by simpa using exp_bound' hu hu' (n := 16) (by decide))
    (exp_pos _).le (by positivity)

private theorem base_upper (B : Shape) {u c : ℝ} (hu : 0 ≤ u)
    (hc : 0 ≤ c) (h : 3 + u ≤ π * step B)
    (hx : 1 ≤ c * (2.718281828459045 ^ 3 * ∑ i ∈ Finset.range 16, u^i / i.factorial)) :
    base B ≤ c := by
  rw [base, exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ hc)
  have h₃ : 2.718281828459045 ^ 3 ≤ exp 3 := by
    simpa only [exp_one_pow,Nat.cast_ofNat] using
      pow_le_pow_left₀ (by norm_num) exp_precise.1 3
  refine le_trans ?_ (exp_le_exp.mpr h)
  rw [exp_add]
  exact mul_le_mul h₃ (sum_le_exp_of_nonneg hu _) (by positivity) (exp_pos _).le

set_option maxHeartbeats 1500000 in
theorem square_exp_precise : 0.043213918263 ≤ base square ∧ base square ≤ 0.043213918264 := by
  constructor
  · apply base_lower square (u := 0.141592653590) (by norm_num) (by norm_num) (by norm_num)
    · rw [step]; linarith [pi_lt_d20]
    · norm_num [Finset.sum_range_succ,Nat.factorial]
  · apply base_upper square (u := 0.141592653589) (by norm_num) (by norm_num)
    · rw [step]; linarith [pi_gt_d20]
    · norm_num [Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 1500000 in
theorem triangle_exp_precise : 0.026579933476 ≤ base triangle ∧ base triangle ≤ 0.026579933477 := by
  constructor
  · apply base_lower triangle (u := 0.627598728469) (by norm_num) (by norm_num) (by norm_num)
    · rw [step]
      nlinarith [pi_lt_d20,d_enclosure.2,d_pos]
    · norm_num [Finset.sum_range_succ,Nat.factorial]
  · apply base_upper triangle (u := 0.627598728468) (by norm_num) (by norm_num)
    · rw [step]
      nlinarith [pi_gt_d20,d_enclosure.1]
    · norm_num [Finset.sum_range_succ,Nat.factorial]

theorem square_base : 0.0432139 ≤ base square ∧ base square ≤ 0.043214 := by
  constructor <;> linarith [square_exp_precise.1,square_exp_precise.2]

theorem triangle_base : 0.0265799 ≤ base triangle ∧ base triangle ≤ 0.02658 := by
  constructor <;> linarith [triangle_exp_precise.1,triangle_exp_precise.2]

theorem base_le (B : Shape) : base B ≤ 0.044 := by
  cases B
  · linarith [square_base.2]
  · linarith [triangle_base.2]

private def sqMass (q : ℝ) := 1 + 4*q + 4*q^2 + 4*q^4 + 8*q^5

private def triMass (q : ℝ) := 1 + 6*q + 6*q^3 + 6*q^4

private theorem sqMass_mono {q t : ℝ} (hq : 0 ≤ q) (h : q ≤ t) : sqMass q ≤ sqMass t := by
  unfold sqMass
  gcongr

private theorem triMass_mono {q t : ℝ} (hq : 0 ≤ q) (h : q ≤ t) : triMass q ≤ triMass t := by
  unfold triMass
  gcongr

theorem theta_tri_lt : theta triTorus (G 1) < 4/3 := by
  have ht := (envelope triangle (base_le triangle) (fun _ => 1)
    (fun n hn => by
      have h : (7:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith) (fun _ _ => zero_le_one)).2.2
  simp only [head_triangle,cell,one_mul] at ht
  have h := triMass_mono (base_pos _).le triangle_base.2
  unfold triMass at h
  linarith

theorem Δθ_enclosure : 0.02074 ≤ Δθ 1 ∧ Δθ 1 ≤ 0.02075 := by
  have he (B : Shape) := (envelope B (base_le B) (fun _ => 1)
    (fun n hn => by
      have h : (7:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith) (fun _ _ => zero_le_one)).2
  have hs := he square
  have ht := he triangle
  simp only [head_square,cell,one_mul] at hs
  simp only [head_triangle,cell,one_mul] at ht
  have h₁ := sqMass_mono (by norm_num) square_base.1
  have h₂ := sqMass_mono (base_pos _).le square_base.2
  have h₃ := triMass_mono (by norm_num) triangle_base.1
  have h₄ := triMass_mono (base_pos _).le triangle_base.2
  unfold sqMass at h₁ h₂
  unfold triMass at h₃ h₄
  unfold Δθ Δ
  constructor <;> linarith


/-- The nonnegative term in the identity for C minus U. At t = 0 it is
1/u, a common contribution that cancels between the two lattices. -/
def corr (u t : ℝ) := (t-1)^2 / D u t

theorem corr_nonneg {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ corr u t := div_nonneg (sq_nonneg _) (D_pos hu hu' ht).le

private theorem corr_tail {u : ℝ} (_hu : 0 < u) (hu' : u ≤ 1)
    (B : Shape) (n : ℕ) (hn : 7 ≤ n) : corr u (scale B * n) ≤ (n:ℝ)^2 := by
  have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 1 ≤ scale B * n := by
    cases B
    · rw [scale]; nlinarith [beta_enclosure.1]
    · rw [scale,one_mul]; linarith
  have h₂ : scale B * n ≤ n := by
    cases B
    · rw [scale]; nlinarith [beta_enclosure.2]
    · rw [scale,one_mul]
  have hd : 1 ≤ D u (scale B * n) := by unfold D; nlinarith
  rw [corr,div_le_iff₀ (zero_lt_one.trans_le hd)]
  refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) hd)
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

def corrG (u x : ℝ) := corr u (beta*x) * G 1 x

theorem corr_envelope (B : Shape) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    Summable (fun k => corrG u (sk (cell B) k)) ∧
      headSum B (corr u) ≤ theta (cell B) (corrG u) ∧
      theta (cell B) (corrG u) ≤ headSum B (corr u) + 0.0000035 :=
  envelope B (base_le B) _ (corr_tail hu hu' B) (corr_nonneg hu hu')

private theorem corr_lower {u c t r q k : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (ht : 0 ≤ t)
    (hr : t ≤ r) (hc : 0 ≤ c) (h : c ≤ k * (t-1)^2 * q) :
    c / D u r ≤ k * (corr u t * q) := by
  rw [corr, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc]
  apply div_le_div₀ (hc.trans h) h (D_pos hu hu' ht)
  unfold D
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu'))

private theorem corr_upper {u c t r q k : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hr : 0 ≤ r)
    (ht : r ≤ t) (hc : 0 ≤ c) (h : k * (t-1)^2 * q ≤ c) :
    k * (corr u t * q) ≤ c / D u r := by
  rw [corr, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc]
  apply div_le_div₀ hc h (D_pos hu hu' hr)
  unfold D
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu'))

private theorem lower_sq {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    corr u 0 + lowerSq u ≤ headSum square (corr u) := by
  have hp := beta_pos
  have hq := base_pos square
  rw [head_square,lowerSq]
  refine le_trans ?_ (le_add_of_nonneg_right
    (show 0 ≤ 8 * (corr u (beta*5) * base square^5) from
      mul_nonneg (by norm_num) (mul_nonneg (corr_nonneg hu hu' _ (by positivity)) (by positivity))))
  refine le_trans ?_ (le_add_of_nonneg_right
    (show 0 ≤ 4 * (corr u (beta*4) * base square^4) from
      mul_nonneg (by norm_num) (mul_nonneg (corr_nonneg hu hu' _ (by positivity)) (by positivity))))
  rw [← add_assoc]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · apply corr_lower hu hu' hp.le (by linarith [beta_enclosure.2]) (by norm_num)
    rw [show (beta-1)^2 = (1-beta)^2 by ring]
    refine le_trans (b := 4 * (1 - 0.8660255)^2 * 0.0432139) (by norm_num) ?_
    gcongr
    · exact beta_enclosure.2
    · exact square_base.1
  · apply corr_lower hu hu' (by positivity) (by linarith [beta_enclosure.2]) (by norm_num)
    refine le_trans (b := 4 * (0.8660254*2-1)^2 * 0.0432139^2) (by norm_num) ?_
    gcongr
    · exact beta_enclosure.1
    · exact square_base.1

private theorem upper_sq {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    headSum square (corr u) ≤ corr u 0 + upperSq u := by
  have hp := beta_pos
  have hq := base_pos square
  rw [head_square,upperSq,← add_assoc,← add_assoc,← add_assoc]
  refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) ?_
  · apply corr_upper hu hu' (by norm_num) (by linarith [beta_enclosure.1]) (by norm_num)
    rw [show (beta-1)^2 = (1-beta)^2 by ring]
    refine le_trans (b := 4 * (1 - 0.8660254)^2 * 0.043214) ?_ (by norm_num)
    gcongr
    · linarith [beta_enclosure.2]
    · exact beta_enclosure.1
    · exact square_base.2
  · apply corr_upper hu hu' (by norm_num) (by linarith [beta_enclosure.1]) (by norm_num)
    refine le_trans (b := 4 * (0.8660255*2-1)^2 * 0.043214^2) ?_ (by norm_num)
    gcongr
    · linarith [beta_enclosure.1]
    · exact beta_enclosure.2
    · exact square_base.2
  · apply corr_upper hu hu' (by norm_num) (by linarith [beta_enclosure.1]) (by norm_num)
    refine le_trans (b := 4 * (0.8660255*4-1)^2 * 0.043214^4) ?_ (by norm_num)
    gcongr
    · linarith [beta_enclosure.1]
    · exact beta_enclosure.2
    · exact square_base.2
  · apply corr_upper hu hu' (by norm_num) (by linarith [beta_enclosure.1]) (by norm_num)
    refine le_trans (b := 8 * (0.8660255*5-1)^2 * 0.043214^5) ?_ (by norm_num)
    gcongr
    · linarith [beta_enclosure.1]
    · exact beta_enclosure.2
    · exact square_base.2

private theorem lower_tri {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    corr u 0 + lowerTri u ≤ headSum triangle (corr u) := by
  have h₁ : corr u 1 = 0 := by simp [corr]
  rw [head_triangle,h₁,zero_mul,mul_zero,add_zero,lowerTri,← add_assoc]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · apply corr_lower hu hu' (by norm_num) le_rfl (by norm_num)
    refine le_trans (b := 6 * (3-1)^2 * 0.0265799^3) (by norm_num) ?_
    gcongr
    exact triangle_base.1
  · apply corr_lower hu hu' (by norm_num) le_rfl (by norm_num)
    refine le_trans (b := 6 * (4-1)^2 * 0.0265799^4) (by norm_num) ?_
    gcongr
    exact triangle_base.1

private theorem upper_tri {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    headSum triangle (corr u) + 0.0000035 ≤ corr u 0 + 0.00049 := by
  have hq := base_pos triangle
  have h₁ : corr u 1 = 0 := by simp [corr]
  have h₃ : 6 * (corr u 3 * base triangle^3) ≤ 0.000451 := by
    rw [← div_one 0.000451, ← D_one u]
    apply corr_upper hu hu' (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (b := 6 * (3-1)^2 * 0.02658^3) ?_ (by norm_num)
    gcongr
    exact triangle_base.2
  have h₄ : 6 * (corr u 4 * base triangle^4) ≤ 0.000027 := by
    rw [← div_one 0.000027, ← D_one u]
    apply corr_upper hu hu' (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (b := 6 * (4-1)^2 * 0.02658^4) ?_ (by norm_num)
    gcongr
    exact triangle_base.2
  rw [head_triangle,h₁]
  linarith

/-- The rational correction is positive after the contact polynomial is
subtracted, and admits the stated quadratic upper bound. -/
theorem correction_enclosure {z : ℝ} (hz : 0 < z) :
    p (s z) * Δθ 1 < Δ (corrG (s z)) ∧
    Δ (corrG (s z)) < (p (s z) + allowance (s z)) * Δθ 1 := by
  have hu := s_pos hz
  have hu' := (s_lt_one hz).le
  have hs := (corr_envelope square hu hu').2
  have ht := (corr_envelope triangle hu hu').2
  simp only [cell] at hs ht
  have hp := p_nonneg hu.le
  have ha := allowance_pos hu.le hu'
  rw [Δ]
  constructor
  · have h := mul_le_mul_of_nonneg_left Δθ_enclosure.2 hp
    linarith [lower_sq hu hu',upper_tri hu hu',lower_polynomial hz]
  · have h := mul_le_mul_of_nonneg_left Δθ_enclosure.1 (add_nonneg hp ha.le)
    linarith [upper_sq hu hu',lower_tri hu hu',upper_polynomial hz]

end Vortex.SquareBounds
