module

public import ExactCertificates.Large
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Derivative bounds and the infinite tail for large K

The common profile, including its first two derivatives, decays as
100 D x exp(-D x) for x ≥ 1. For summing the jets we use the geometric
majorant n+2 ≤ 2⋅2ⁿ to obtain a direct estimate of the infinite series.
-/

@[expose] public section
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real
open scoped Topology

private def factorD (s c x : ℝ) := -c / (1 + (1-s)*x)^2

private def factorDD (s c x : ℝ) := 2*c*(1-s) / (1 + (1-s)*x)^3

private def multiplier (s d c x : ℝ) := factorD s c x - d * largeFactor s c x

private def multiplierD (s d c x : ℝ) :=
  factorDD s c x - 2*d*factorD s c x + d^2*largeFactor s c x

private def front (d c x : ℝ) := nodeQ 1 * largeU d c * exp (-d*x)

variable {s d c x : ℝ}

private theorem factorDeriv (c : ℝ) (hx : 1 + (1-s)*x ≠ 0) :
    HasDerivAt (largeFactor s c) (factorD s c x) x := by
  have h := hasDerivAt_id' x
  convert ((h.const_mul c).div ((h.const_mul (1-s)).const_add 1) hx).const_sub 1 using 1
  · rfl
  unfold factorD
  field_simp
  ring

private theorem factorSecond (c : ℝ) (hx : 1 + (1-s)*x ≠ 0) :
    HasDerivAt (factorD s c) (factorDD s c x) x := by
  have h := hasDerivAt_id' x
  convert (hasDerivAt_const x (-c)).div (((h.const_mul (1-s)).const_add 1).pow 2)
    (pow_ne_zero 2 hx) using 1
  · rfl
  simp only [Pi.pow_apply]
  unfold factorDD
  field_simp
  ring

private theorem frontDeriv (d c x : ℝ) :
    HasDerivAt (front d c) (-d * front d c x) x := by
  convert (((hasDerivAt_id' x).const_mul (-d)).exp.const_mul (nodeQ 1 * largeU d c)) using 1
  · rfl
  unfold front
  ring

private theorem first (d c : ℝ) (hx : 1 + (1-s)*x ≠ 0) :
    deriv (largeProfile s d c) x = front d c x * multiplier s d c x := by
  change deriv (front d c * largeFactor s c) x = _
  rw [((frontDeriv d c x).mul (factorDeriv c hx)).deriv]
  unfold multiplier
  ring

private theorem second (d c : ℝ) (hx : 1 + (1-s)*x ≠ 0) :
    deriv (deriv (largeProfile s d c)) x = front d c x * multiplierD s d c x := by
  have he : deriv (largeProfile s d c) =ᶠ[𝓝 x] (front d c * multiplier s d c) := by
    have he : ∀ᶠ t in 𝓝 x, 1 + (1-s)*t ≠ 0 :=
      ContinuousAt.eventually_ne (g := fun t => 1 + (1-s)*t) (by fun_prop) hx
    exact he.mono (fun _ h => first _ _ h)
  have h : HasDerivAt (multiplier s d c) (factorDD s c x - d*factorD s c x) x :=
    (factorSecond c hx).sub ((factorDeriv c hx).const_mul d)
  rw [he.deriv_eq, ((frontDeriv d c x).mul h).deriv]
  unfold multiplier multiplierD
  ring

private theorem factor_bounds (hs : 0 ≤ s) (hs' : s ≤ 1) (hc : -1 ≤ c) (hc' : c ≤ 4)
    (hx : 1 ≤ x) :
    |largeFactor s c x| ≤ 8*x ∧ |factorD s c x| ≤ 8*x ∧ |factorDD s c x| ≤ 8*x := by
  have hden : 1 ≤ 1 + (1-s)*x := by nlinarith
  have h : |c| ≤ 4 := abs_le.mpr ⟨by linarith, hc'⟩
  have hx' : 0 ≤ x := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold largeFactor
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_div, abs_mul, abs_of_nonneg hx', abs_of_pos (by linarith : 0 < 1 + (1-s)*x)]
    have ha := div_le_self (by positivity : 0 ≤ |c| * x) hden
    nlinarith
  · unfold factorD
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg (1 + (1-s)*x))]
    exact (div_le_self (abs_nonneg c) (one_le_pow₀ hden)).trans (by linarith)
  · unfold factorDD
    have hp : 0 < 1 + (1-s)*x := by linarith
    have hn := sub_nonneg.mpr hs'
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg hn, abs_of_pos (pow_pos hp 3)]
    exact (div_le_self (by positivity) (one_le_pow₀ hden)).trans (by nlinarith)

private theorem multiplier_bounds (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 31 < d)
    (hc : -1 ≤ c) (hc' : c ≤ 4) (hx : 1 ≤ x) :
    |largeFactor s c x| ≤ 100*d^2*x ∧ |multiplier s d c x| ≤ 100*d^2*x ∧
    |multiplierD s d c x| ≤ 100*d^2*x := by
  obtain ⟨hf, hg, hh⟩ := factor_bounds hs hs' hc hc' hx
  have hd₀ : 0 < d := by linarith
  have hx₀ : 0 < x := by linarith
  have h₁ : 1 ≤ d^2 := one_le_pow₀ (by linarith)
  have h₂ : d ≤ d^2 := by nlinarith
  refine ⟨hf.trans (by nlinarith), ?_, ?_⟩
  · unfold multiplier
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hd₀]
    nlinarith [mul_le_mul_of_nonneg_left hf hd₀.le]
  · unfold multiplierD
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [abs_mul, abs_mul (d^2), abs_of_pos (by positivity : 0 < 2*d), abs_of_nonneg (sq_nonneg d)]
    nlinarith [mul_le_mul_of_nonneg_left hg hd₀.le, mul_le_mul_of_nonneg_left hf (sq_nonneg d)]

private theorem with_front (hd : 31 < d) (hc : -1 ≤ c)
    {y : ℝ} (h : |y| ≤ 100*d^2*x) :
    |front d c x * y| ≤ 100*d*x*exp (-d*x) := by
  have hq := nodeQ_first_pos
  have hu := (largeU_bounds hd hc).1
  have hd₀ : 0 < d := by linarith
  have hp : 0 < d+c := by linarith
  have h₁ : nodeQ 1 * largeU d c ≤ 1/d := by
    rw [largeU, ← div_eq_mul_inv, div_le_div_iff₀ hp hd₀]
    nlinarith [nodeQ_first]
  unfold front
  rw [abs_mul, abs_of_pos (show 0 < nodeQ 1 * largeU d c * exp (-d*x) by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) h (abs_nonneg _)
    (by positivity)).trans (by field_simp; exact le_rfl)

theorem largeProfile_remote (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 31 < d)
    (hc : -1 ≤ c) (hc' : c ≤ 4) (hx : 1 ≤ x) :
    let f := largeProfile s d c
    let b := 100*d*x*exp (-d*x)
    |f x| ≤ b ∧ |deriv f x| ≤ b ∧ |deriv (deriv f) x| ≤ b := by
  have hn : 1 + (1-s)*x ≠ 0 := by nlinarith
  obtain ⟨hf, hg, hh⟩ := multiplier_bounds hs hs' hd hc hc' hx
  dsimp only
  rw [first _ _ hn, second _ _ hn]
  exact ⟨with_front hd hc hf, with_front hd hc hg, with_front hd hc hh⟩

private theorem x_exp_monotone {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) :
    b * exp (-b) ≤ a * exp (-a) := by
  have h : b ≤ a * exp (b-a) := by
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (by linarith : 0 ≤ a)]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add, show b-a + -b = -a by ring]

theorem remote_decay (hd : 31 < d) (hx : 1 ≤ x) :
    100*d*x*exp (-d*x) < 2/10^10 := by
  have h₁ : 31 ≤ d*x := by nlinarith
  have h₂ : exp (-31) ≤ (368/1000 : ℝ)^31 := by
    convert pow_le_pow_left₀ (exp_pos (-1)).le
      (exp_neg_one_lt_d9.le.trans (by norm_num : (0.3678794412:ℝ) ≤ 368/1000)) 31 using 1
    rw [← exp_nat_mul]
    norm_num
  rw [neg_mul]
  linarith only [x_exp_monotone (by norm_num) h₁, h₂]

/-- The upper bound for input jet norms, at the integer node n+3. -/
def remoteJet (s d c : ℝ) (n : ℕ) :=
  42 * exp (n+3) * max |largeProfile s d c (n+2)| |deriv (largeProfile s d c) (n+2)|

private theorem ratio_bound : 0 < exp (-30) ∧ exp (-30) ≤ 1/10^13 := by
  refine ⟨exp_pos _, ?_⟩
  have h : exp (-30) ≤ (368/1000 : ℝ)^30 := by
    convert pow_le_pow_left₀ (exp_pos (-1)).le
      (exp_neg_one_lt_d9.le.trans (by norm_num : (0.3678794412:ℝ) ≤ 368/1000)) 30 using 1
    rw [← exp_nat_mul]
    norm_num
  exact h.trans (by norm_num)

private theorem linear_geometric (n : ℕ) : (n:ℝ)+2 ≤ 2 * 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

private def remoteConstant := 42*100*31*exp 1*2*exp (-30)^2

private theorem remoteJet_bound (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 31 < d)
    (hc : -1 ≤ c) (hc' : c ≤ 4) (n : ℕ) :
    remoteJet s d c n ≤ remoteConstant * (2 * exp (-30))^n := by
  have hx : (1:ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hf, hg, _⟩ := largeProfile_remote hs hs' hd hc hc' hx
  have h : 31*((n:ℝ)+2) ≤ d*(n+2) := by nlinarith
  have he := x_exp_monotone (by linarith) h
  unfold remoteJet
  calc
    _ ≤ 42 * exp (n+3) * (100*d*(n+2)*exp (-d*(n+2))) :=
      mul_le_mul_of_nonneg_left (max_le hf hg) (by positivity)
    _ ≤ 42 * exp (n+3) * (100 * (31*(n+2)*exp (-(31*(n+2))))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [neg_mul]
      linarith only [he]
    _ = 42*100*31*exp 1*exp (-30)^2 * exp (-30)^n * (n+2) := by
      rw [← exp_nat_mul, ← exp_nat_mul, show - (31 * ((n:ℝ) + 2)) =
           1 + (2:ℕ) * (-30:ℝ) + n * (-30) - (n+3) by push_cast; ring,
          exp_sub, exp_add, exp_add]
      field_simp
      ring_nf
      rw [← exp_add]
      norm_num
    _ ≤ 42*100*31*exp 1*exp (-30)^2 * exp (-30)^n * (2 * 2^n) :=
      mul_le_mul_of_nonneg_left (linear_geometric n) (by positivity)
    _ = _ := by rw [mul_pow]; unfold remoteConstant; ring

theorem remoteJet_sum (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 31 < d)
    (hc : -1 ≤ c) (hc' : c ≤ 4) :
    Summable (remoteJet s d c) ∧
    1380000 * 40145 * (∑' n : ℕ, remoteJet s d c n) < 1/10^8 := by
  obtain ⟨hq,hq'⟩ := ratio_bound
  have h₁ : 2*exp (-30) < 1 := by linarith
  have h₂ := (summable_geometric_of_lt_one (by positivity) h₁).mul_left remoteConstant
  have hb := remoteJet_bound hs hs' hd hc hc'
  have hn : ∀ n, 0 ≤ remoteJet s d c n := by intro n; unfold remoteJet; positivity
  have hsum := h₂.of_nonneg_of_le hn hb
  refine ⟨hsum, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hsum.tsum_le_tsum hb h₂)
    (by norm_num)) ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) h₁]
  have h₃ : remoteConstant ≤ 42*100*31*3*2*(1/10^13:ℝ)^2 := by
    unfold remoteConstant
    have he := exp_one_lt_three.le
    gcongr
  have h₄ : 0 < 1 - 2 * exp (-30) := by linarith
  field_simp
  linarith

end
end TriangularVortexLattices.ExactCertificates
