import ExactCertificates.PoleTail

/-!
# Finite column sums without decimal quadrature

Instead of using the same amplitude estimate for the whole frequency
band, split it at |y| = 3/5. The inner band has faster exponential decay
and the outer band has smaller amplitude and rate. These estimates are
only needed for t ≥ 1. They suffice for an absolute coupling bound of
68000, even if the finite inverse norm is rounded up to 20.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real MeasureTheory Spectrum

namespace Band

private theorem inner_decay {y : ℝ} (hy : |y| ≤ 3/5) :
    (rate (bandWidth y)⁻¹).re ≤ -(189/100) := by
  have hh : 0 < h := by norm_num [h]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  have he : (bandWidth y)⁻¹.re / beta = h / (3/4 * (h^2+y^2)) := by
    rw [Complex.inv_re, bandWidth_re, bandWidth_normSq]
    have hb := beta_pos
    field_simp
  have hl : h / (3/4 * (h^2 + (3/5)^2)) ≤ h / (3/4 * (h^2 + y^2)) :=
    div_le_div_of_nonneg_left hh.le (by positivity) (by linarith only [hs])
  rw [rate_re, he]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hl h) Real.pi_pos.le).trans ?_
  unfold h
  linarith only [Real.pi_gt_d6]

private theorem outer_amplitude {y : ℝ} (hy : 3/5 ≤ |y|) : ‖(bandWidth y)⁻¹‖ ≤ 17/10 := by
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/5) hy 2
  rw [sq_abs] at hs
  have hv : 10/17 ≤ ‖bandWidth y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, bandWidth_normSq, h]
    linarith only [hs]
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num) hv).trans_eq (by norm_num)

private theorem outer_rate {y : ℝ} (hy : 3/5 ≤ |y|) : ‖rate (bandWidth y)⁻¹‖ ≤ 8 := by
  have hd := div_le_div₀ (by norm_num : (0:ℝ) ≤ 17/10) (outer_amplitude hy)
    (by norm_num : (0:ℝ) < 433/500) beta_bounds.1
  have hb := beta_pos
  apply (rate_norm _).trans
  exact (mul_le_mul pi_lt_d4.le (add_le_add le_rfl hd)
    (by unfold h; positivity) (by norm_num)).trans (by norm_num [h])

private theorem inner_ratio {y t : ℝ} (hy : |y| ≤ 3/5) (ht : 1 ≤ t) :
    exp ((rate (bandWidth y)⁻¹).re * t) ≤ exp (-(69/100)*t) / 3 := by
  have he : 3 ≤ exp (6/5) := by
    rw [show (6/5:ℝ) = 1 + 1/5 by norm_num, exp_add]
    exact le_trans (by norm_num)
      (mul_le_mul exp_one_gt_d9.le (add_one_le_exp (1/5)) (by norm_num) (exp_pos _).le)
  refine le_trans (exp_le_exp.mpr (show (rate (bandWidth y)⁻¹).re * t ≤ -(69/100)*t - 6/5
    by nlinarith only [ht, mul_le_mul_of_nonneg_right (inner_decay hy) (by linarith : 0 ≤ t)])) ?_
  rw [exp_sub]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) he

/-- The normalized transformed value and slope of a single frequency,
with the input coefficient omitted. -/
theorem kernel_estimates {y t : ℝ} (hy : |y| ≤ 15/18) (ht : 1 ≤ t) :
    let z := (bandWidth y)⁻¹
    let c := exp (-(69/100)*t)
    ‖z‖ * exp ((rate z).re*t) ≤ 17/10 * c ∧
      ‖rate z‖ * ‖z‖ * exp ((rate z).re*t) ≤ 16 * c := by
  dsimp only
  rcases le_total |y| (3/5) with h₁|h₁
  · have hb := mul_pos beta_pos (show 0 < h by norm_num [h])
    have hw : beta*h ≤ ‖bandWidth y‖ :=
      (bandWidth_re y).ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hu : ‖(bandWidth y)⁻¹‖ ≤ (beta*h)⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ hb hw
    have hv := hu.trans normalization_amplitude
    have hr : ‖rate (bandWidth y)⁻¹‖ ≤ 14 :=
      (rate_norm _).trans ((mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (div_le_div_of_nonneg_right hu beta_pos.le)) pi_pos.le).trans
        transform_rate)
    have hs := inner_ratio h₁ ht
    constructor
    · exact (mul_le_mul hv hs (exp_pos _).le (by norm_num)).trans
        (by linarith only [exp_pos (-(69/100)*t)])
    · exact (mul_le_mul (mul_le_mul hr hv (norm_nonneg _) (by norm_num))
        hs (exp_pos _).le (by norm_num)).trans (by linarith only [exp_pos (-(69/100)*t)])
  · have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (transform_decay hy)
      (by linarith : 0 ≤ t))
    have hv := outer_amplitude h₁
    exact ⟨mul_le_mul hv he (exp_pos _).le (by norm_num), mul_le_mul
      ((mul_le_mul (outer_rate h₁) hv (norm_nonneg _) (by norm_num)).trans (by norm_num))
      he (exp_pos _).le (by norm_num)⟩

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} (B : Band μ)

private theorem dual_estimate (k : ℕ) {c t : ℝ}
    (h : ∀ y, |y| ≤ 15/18 → let z := (bandWidth y)⁻¹
      ‖rate z‖^k * ‖z‖ * exp ((rate z).re*t) ≤ c) :
    |iteratedDeriv k B.spectrum.dual.normalized.profile t| ≤ c * B.spectrum.mass := by
  rw [Waves.iterated]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Waves.moment, Spectrum.mass, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (B.integrable.norm.const_mul _)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Waves.term_norm, Waves.coeff, norm_mul, norm_pow]
  let z := (bandWidth (B.freq y))⁻¹
  change ‖rate z‖ ^ k * ‖z * B.weight y‖ * exp ((rate z).re*t) ≤ c * ‖B.weight y‖
  rw [norm_mul, ← mul_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h _ (B.bound y)) (norm_nonneg _)

theorem dual_jet {t : ℝ} (ht : 1 ≤ t) :
    let f := B.spectrum.dual.normalized.profile
    let u := exp (-(69/100)*t)
    |f t| ≤ 17/10 * u * B.spectrum.mass ∧ |deriv f t| ≤ 16 * u * B.spectrum.mass := by
  dsimp only
  constructor
  · rw [← iteratedDeriv_zero (f := B.spectrum.dual.normalized.profile)]
    apply B.dual_estimate
    intro y hy
    simpa only [pow_zero, one_mul] using (kernel_estimates hy ht).1
  · rw [← iteratedDeriv_one]
    apply B.dual_estimate
    intro y hy
    simpa only [pow_one] using (kernel_estimates hy ht).2

theorem jet_envelope {m : ℤ} (hm : m ∈ nodes) (hM : B.spectrum.mass ≤ 120) :
    profileJetNorm B.spectrum.dual.normalized.profile m ≤
      2940 * (1 / nodeQ (m%36)) * exp ((jetRate m - 69/100) * m) := by
  have hq : 0 < nodeQ (m%36) := (by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hm.2)
  have ht : (1:ℝ) ≤ m := by exact_mod_cast (show (1:ℤ) ≤ m from hm.1)
  obtain ⟨hv,hd⟩ := B.dual_jet ht
  have hv' := hv.trans (mul_le_mul_of_nonneg_left hM (by positivity))
  have hd' := hd.trans (mul_le_mul_of_nonneg_left hM (by positivity))
  apply (jetNorm_split hm _ _).trans
  refine (mul_le_mul_of_nonneg_left (add_le_add hd'
    (mul_le_mul (show 1 + |jetShift m| ≤ 5 by linarith [jetShift_bound hm.2])
      hv' (abs_nonneg _) (by norm_num))) (by positivity)).trans_eq ?_
  rw [show (jetRate m - 69/100) * (m:ℝ) = jetRate m*m + -(69/100)*m by ring, exp_add]
  ring

private def rowBound (m : ℤ) : ℤ :=
  if m ∈ coreNodes then 2940 * reciprocalQBound (m%36) else 1

private theorem row_check :
    (∀ m ∈ finiteNodes, m ∉ coreNodes → 25 ≤ m) ∧
      (∑ m ∈ finiteNodes, rowBound m) < 68000 := by
  decide +kernel

private theorem row_bound {m : ℤ} (hm : m ∈ finiteNodes) (hM : B.spectrum.mass ≤ 120) :
    profileJetNorm B.spectrum.dual.normalized.profile m ≤ rowBound m := by
  have hn := ((mem_finiteNodes _).mp hm).1
  have hq : 0 < nodeQ (m%36) := (by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hn.2)
  apply (B.jet_envelope hn hM).trans
  unfold rowBound jetRate
  split_ifs with hc
  · have ht : (0:ℝ) ≤ m := by exact_mod_cast hn.1.le
    push_cast
    refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [pi_lt_d4]) ht))).trans ?_
    exact mul_le_mul_of_nonneg_left (reciprocalQ_bound hn.2) (by norm_num)
  · have ht : (25:ℝ) ≤ m := by exact_mod_cast row_check.1 m hm hc
    have he : exp ((0-69/100)*(m:ℝ)) ≤ (1/2:ℝ)^16 := by
      refine (exp_le_exp.mpr (show (0-69/100)*(m:ℝ) ≤ (16:ℕ)*(-1:ℝ)
        by push_cast; linarith)).trans ?_
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (exp_neg_one_lt_d9.le.trans (by norm_num)) _
    have h : 1 / nodeQ (m%36) ≤ 7 := (div_le_iff₀ hq).mpr (by linarith [nodeQ_lower hn.2])
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2940))
      he (exp_pos _).le (by norm_num)).trans (by norm_num)

/-- The finite output norm of a transformed column, uniformly in the center. -/
theorem finite_sum (hM : B.spectrum.mass ≤ 120) :
    (∑ m ∈ finiteNodes, profileJetNorm B.spectrum.dual.normalized.profile m) < 68000 := by
  apply (Finset.sum_le_sum fun m hm => B.row_bound hm hM).trans_lt
  exact_mod_cast row_check.2

end Band

theorem Pole.finite_sum (j : Pole.Order) (n : ℤ) :
    (∑ m ∈ finiteNodes, profileJetNorm (Pole.poleDual j n) m) < 68000 :=
  (Pole.poleBand j n).finite_sum (Pole.pole_mass j n)
end
end TriangularVortexLattices.ExactCertificates
