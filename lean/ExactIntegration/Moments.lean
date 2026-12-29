module

public import ExactIntegration.Kernel
public import ExactCertificates.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The positive mixture and its moments

The scaled variable is `t = βr²`. The density is integrated against Lebesgue
measure on the half-line, including at zero thickness. Its total mass gives the
first shell value of the continuous dipolar multiplier. The comparison
coefficient `b₁` is defined by the integral of the polynomial `C`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates

namespace Vortex

def beta : ℝ := √3 / 2

def v : ℝ := beta / (2 * π)

def R (K : ℝ) : ℝ := √(K / beta)

def s (z : ℝ) : ℝ := z / (1 + z)

/-- Density of `λ_K` in the moment formulas. -/
def lambdaDensity (a K z : ℝ) : ℝ :=
  R K * exp (-((a * R K) ^ 2) * z) / (π * √z * (1 + z))

/-- The moment of order `j` for thickness `a` and scale `K`. -/
def moment (a K : ℝ) (j : ℕ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), s z ^ j * lambdaDensity a K z

/-- The one-component comparison threshold in the paper. -/
def b₁ (a : ℝ) : ℝ :=
  (∫ z in Ioi (0 : ℝ), C v (s z) * lambdaDensity a 1 z)⁻¹

theorem beta_pos : 0 < beta := by
  unfold beta
  positivity

theorem v_pos : 0 < v := by
  unfold v
  exact div_pos beta_pos (by positivity)

theorem R_pos {K : ℝ} (hK : 0 < K) : 0 < R K :=
  Real.sqrt_pos.mpr (div_pos hK beta_pos)

theorem R_sq {K : ℝ} (hK : 0 ≤ K) : R K ^ 2 = K / beta :=
  Real.sq_sqrt (div_nonneg hK beta_pos.le)

theorem s_pos {z : ℝ} (hz : 0 < z) : 0 < s z := by
  unfold s
  positivity

theorem s_lt_one {z : ℝ} (hz : 0 < z) : s z < 1 := by
  unfold s
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem lambdaDensity_pos (a : ℝ) {K z : ℝ} (hK : 0 < K) (hz : 0 < z) :
    0 < lambdaDensity a K z := by
  have hR := R_pos hK
  unfold lambdaDensity
  positivity

/-- The change of variable `y = R_K² z` in the rational integral. -/
theorem F_eq_U_integral {a K t : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (ht : 0 ≤ t) :
    F a (R K * √t) =
      ∫ z in Ioi (0 : ℝ), U (s z) t * lambdaDensity a K z := by
  have hR := R_pos hK
  let r := R K * √t
  have hr : 0 ≤ r := mul_nonneg hR.le (Real.sqrt_nonneg _)
  have hscale := integral_comp_mul_left_Ioi'
    (fun y ↦ r ^ 2 / (r ^ 2 + y) * (exp (-(a ^ 2) * y) / √y)) 0 (sq_pos_of_pos hR)
  rw [smul_eq_mul, mul_zero] at hscale
  rw [F_eq_integral_rational ha hr, ← hscale, ← mul_assoc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  have hz' := mem_Ioi.mp hz
  have hD : D (s z) t = (t + z) / (1 + z) := by
    unfold D s
    field_simp
    ring
  have hr2 : r ^ 2 = R K ^ 2 * t := by
    unfold r
    rw [mul_pow, Real.sq_sqrt ht]
  have harg : -(a ^ 2) * (R K ^ 2 * z) = -((a * R K) ^ 2) * z := by ring
  dsimp only
  rw [hr2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le, harg,
    ← mul_add, U, hD, lambdaDensity]
  field_simp

theorem F_sqrt_mul_eq_U_integral {a K r : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hr : 0 ≤ r) :
    F a (√K * r) =
      ∫ z in Ioi (0 : ℝ), U (s z) (beta * r ^ 2) * lambdaDensity a K z := by
  have h := F_eq_U_integral ha hK (mul_nonneg beta_pos.le (sq_nonneg r))
  rw [Real.sqrt_mul beta_pos.le, Real.sqrt_sq hr, ← mul_assoc,
    R, ← Real.sqrt_mul (div_pos hK beta_pos).le, div_mul_cancel₀ _ beta_pos.ne'] at h
  exact h

/-- The first shell identifies the total mass of the mixture. -/
theorem integral_lambdaDensity {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    (∫ z in Ioi (0 : ℝ), lambdaDensity a K z) = F a (R K) := by
  have hU (z : ℝ) : U (s z) 1 = 1 := by simp [U, D]
  simpa only [hU, one_mul, Real.sqrt_one, mul_one] using
    (F_eq_U_integral ha hK (zero_le_one : (0 : ℝ) ≤ 1)).symm

theorem moment_zero_eq {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    moment a K 0 = R K * erfcx (a * R K) := by
  simp [moment, integral_lambdaDensity ha hK, F]

theorem integrableOn_lambdaDensity {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    IntegrableOn (lambdaDensity a K) (Ioi 0) := by
  by_contra h
  have hp : 0 < F a (R K) := F_pos (R_pos hK)
  rw [← integral_lambdaDensity ha hK, integral_undef h] at hp
  exact (lt_irrefl _) hp

theorem integrableOn_moment {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (j : ℕ) :
    IntegrableOn (fun z ↦ s z ^ j * lambdaDensity a K z) (Ioi 0) := by
  apply Integrable.mono' (integrableOn_lambdaDensity ha hK)
  · unfold s lambdaDensity
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hs := (s_pos hz).le
  have hd := (lambdaDensity_pos a hK hz).le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs _) hd)]
  exact mul_le_of_le_one_left hd (pow_le_one₀ hs (s_lt_one hz).le)

private theorem positive_integral {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (h : ∀ z : ℝ, 0 < z → 0 < f z) : 0 < ∫ z in Ioi (0 : ℝ), f z := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (h z hz).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hi,
      Set.inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support f from
        fun z hz ↦ (h z hz).ne'), Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem moment_pos {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (j : ℕ) :
    0 < moment a K j :=
  positive_integral (integrableOn_moment ha hK j)
    fun _ hz ↦ mul_pos (pow_pos (s_pos hz) j) (lambdaDensity_pos _ hK hz)

theorem moment_succ_lt {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (j : ℕ) :
    moment a K (j + 1) < moment a K j := by
  have hi := integrableOn_moment ha hK
  rw [← sub_pos, moment, moment, ← integral_sub (hi j) (hi (j + 1))]
  apply positive_integral ((hi j).sub (hi (j+1)))
  intro z hz
  simp only [Pi.sub_apply, pow_succ]
  exact sub_pos.mpr (mul_lt_mul_of_pos_right
    (mul_lt_of_lt_one_right (pow_pos (s_pos hz) j) (s_lt_one hz)) (lambdaDensity_pos _ hK hz))

theorem moment_one_sub_two_pos {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    0 < moment a K 1 - moment a K 2 :=
  sub_pos.mpr (moment_succ_lt ha hK 1)

/-- Integrability and evaluation of the polynomial against `λ_K`. -/
theorem integral_C_moments {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    IntegrableOn (fun z ↦ C v (s z) * lambdaDensity a K z) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), C v (s z) * lambdaDensity a K z) =
      moment a K 0 - (1 - v) * moment a K 1 -
      (73 / 400 * (moment a K 1 - moment a K 2) +
       17 / 250 * (moment a K 2 - moment a K 3) +
       3 / 125 * (moment a K 3 - moment a K 4) +
       3 / 250 * (moment a K 4 - moment a K 5)) := by
  let w := fun (j : ℕ) (z : ℝ) ↦ s z ^ j * lambdaDensity a K z
  have hw : ∀ j, IntegrableOn (w j) (Ioi 0) := integrableOn_moment ha hK
  have e : (fun z ↦ C v (s z) * lambdaDensity a K z) =
      fun z ↦ w 0 z - (1 - v) * w 1 z -
      (73 / 400 * (w 1 z - w 2 z) + 17 / 250 * (w 2 z - w 3 z) +
        3 / 125 * (w 3 z - w 4 z) + 3 / 250 * (w 4 z - w 5 z)) := by
    funext z
    unfold C p
    dsimp [w]
    ring
  have hw1 := (hw 0).sub ((hw 1).const_mul (1 - v))
  have hd (j : ℕ) (c : ℝ) := ((hw j).sub (hw (j+1))).const_mul c
  have h1 := hd 1 (73 / 400)
  have h2 := hd 2 (17 / 250)
  have h3 := hd 3 (3 / 125)
  have h4 := hd 4 (3 / 250)
  rw [e]
  refine ⟨hw1.sub (((h1.add h2).add h3).add h4), ?_⟩
  refine (integral_sub hw1 (((h1.add h2).add h3).add h4)).trans ?_
  rw [integral_add' ((h1.add h2).add h3) h4, integral_add' (h1.add h2) h3, integral_add' h1 h2,
    integral_sub' (hw 0) ((hw 1).const_mul _)]
  simp only [integral_const_mul, integral_sub' (hw _) (hw _)]
  rfl

theorem integral_C_pos {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    0 < ∫ z in Ioi (0 : ℝ), C v (s z) * lambdaDensity a K z := by
  apply positive_integral (integral_C_moments ha hK).1
  intro z hz
  exact mul_pos (C_pos v_pos (s_pos hz).le (s_lt_one hz).le) (lambdaDensity_pos _ hK hz)

theorem b₁_pos {a : ℝ} (ha : 0 ≤ a) : 0 < b₁ a :=
  inv_pos.mpr (integral_C_pos ha zero_lt_one)

theorem b₁_eq_moments {a : ℝ} (ha : 0 ≤ a) :
    b₁ a = (moment a 1 0 - (1 - v) * moment a 1 1 -
      (73 / 400 * (moment a 1 1 - moment a 1 2) +
       17 / 250 * (moment a 1 2 - moment a 1 3) +
       3 / 125 * (moment a 1 3 - moment a 1 4) +
       3 / 250 * (moment a 1 4 - moment a 1 5)))⁻¹ := by
  rw [b₁, (integral_C_moments ha zero_lt_one).2]

/-- The coefficient in the basic one-component gap is strictly positive even
at the endpoint `b = b₁ a`. -/
theorem gap_coefficient_pos {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ b₁ a) :
    0 < b₁ a * (moment a 1 1 - moment a 1 2) + (b₁ a - b) * moment a 1 0 :=
  add_pos_of_pos_of_nonneg
    (mul_pos (b₁_pos ha) (moment_one_sub_two_pos ha zero_lt_one))
    (mul_nonneg (sub_nonneg.mpr hb) (moment_pos ha zero_lt_one 0).le)

/-! ## Recurrence for all moments

Use the primitive `s(z)^j * R_K / π * √z / (1+z) * exp(-x_K²z)`.
The boundary at infinity vanishes even when `x_K = 0`. In that case the
Gaussian term below vanishes identically before any integration.
-/

private def gaussianTerm (x r z : ℝ) : ℝ :=
  x ^ 2 * r * exp (-(x ^ 2) * z) / (π * √z)

private theorem integral_gaussianTerm {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    IntegrableOn (gaussianTerm x r) (Ioi 0) ∧
    (∫ z in Ioi (0 : ℝ), gaussianTerm x r z) = x * r / √π := by
  rcases hx.eq_or_lt with h | hx
  · have hz : gaussianTerm 0 r = 0 := by
      ext z
      simp [gaussianTerm]
    simp [← h, hz, IntegrableOn]
  have h : (∫ z in Ioi (0 : ℝ), gaussianTerm x r z) = x * r / √π := by
    rw [← integral_comp_rpow_Ioi_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hsub :
        (∫ u in Ioi (0 : ℝ), (2 * u ^ ((2 : ℝ) - 1)) • gaussianTerm x r (u ^ (2 : ℝ))) =
          2 * x ^ 2 * r / π * ∫ u in Ioi (0 : ℝ), exp (-(x ^ 2) * u ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu' := mem_Ioi.mp hu
      simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul,
        gaussianTerm, Real.sqrt_sq hu'.le]
      field_simp
    rw [hsub, integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hx.le]
    field_simp
    rw [Real.sq_sqrt Real.pi_pos.le]
  refine ⟨?_, h⟩
  by_contra hi
  rw [integral_undef hi] at h
  exact (show 0 < x * r / √π by positivity).ne h

private theorem s_sum {z : ℝ} (hz : 0 < z) (j : ℕ) :
    z * s z ^ j = 1 + z - ∑ i ∈ Finset.range (j + 1), s z ^ i := by
  have hs : (1 + z) * s z = z := by
    unfold s
    field_simp
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ← ih, pow_succ]
    linear_combination s z ^ j * hs

private theorem hasDerivAt_s_pow {z : ℝ} (hz : 0 < z) (j : ℕ) :
    HasDerivAt (fun u ↦ s u ^ j) (j * s z ^ j / (z * (1 + z))) z := by
  have hs : HasDerivAt s (1 / (1 + z) ^ 2) z := by
    convert (hasDerivAt_id' z).fun_div ((hasDerivAt_id' z).const_add 1)
      (show 1 + z ≠ 0 by positivity) using 1
    · rfl
    ring
  cases j with
  | zero => simpa using hasDerivAt_const z (1 : ℝ)
  | succ j =>
    convert hs.pow (j+1) using 1
    simp only [Nat.add_sub_cancel, pow_succ (s z)]
    unfold s
    field_simp

private def primitiveBase (a K z : ℝ) : ℝ :=
  R K / π * (√z / (1 + z)) * exp (-((a * R K) ^ 2) * z)

private theorem primitiveBase_eq (a K : ℝ) {z : ℝ} (hz : 0 < z) :
    primitiveBase a K z = z * lambdaDensity a K z := by
  unfold primitiveBase lambdaDensity
  field_simp
  rw [Real.sq_sqrt hz.le]

private theorem hasDerivAt_primitiveBase (a K : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (primitiveBase a K)
      ((1 / 2 - s z - (a * R K) ^ 2 * z) * lambdaDensity a K z) z := by
  have hd := (Real.hasDerivAt_sqrt hz.ne').fun_div ((hasDerivAt_id' z).const_add 1)
    (show 1 + z ≠ 0 by positivity)
  have he := ((hasDerivAt_id' z).const_mul (-((a * R K) ^ 2))).exp
  convert (hd.const_mul (R K / π)).fun_mul he using 1
  · rfl
  unfold lambdaDensity s
  field_simp
  rw [Real.sq_sqrt hz.le]
  ring

private def momentPrimitive (a K : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  s z ^ j * primitiveBase a K z

private theorem hasDerivAt_momentPrimitive (a K : ℝ) (j : ℕ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (momentPrimitive a K j)
      ((j + (1 / 2 : ℝ) - (j + 1 : ℝ) * s z - (a * R K) ^ 2 * z) *
        (s z ^ j * lambdaDensity a K z)) z := by
  convert (hasDerivAt_s_pow hz j).fun_mul (hasDerivAt_primitiveBase a K hz) using 1
  · rfl
  rw [primitiveBase_eq a K hz]
  have h : ((j : ℝ) * s z ^ j / (z * (1 + z))) * (z * lambdaDensity a K z) =
      j * (1 - s z) * (s z ^ j * lambdaDensity a K z) := by
    unfold s
    field_simp
    ring
  rw [h]
  ring

private theorem momentPrimitive_tendsto (a : ℝ) {K : ℝ} (hK : 0 < K) (j : ℕ) :
    Tendsto (momentPrimitive a K j) atTop (𝓝 0) := by
  have hR := R_pos hK
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_sqrt_atTop.const_div_atTop (R K / π)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact mul_nonneg (pow_nonneg (s_pos hz).le _) (by unfold primitiveBase; positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have he : exp (-((a * R K) ^ 2) * z) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hz.le)
  have hq : √z / (1 + z) ≤ 1 / √z := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), Real.mul_self_sqrt hz.le]
    linarith
  calc
    momentPrimitive a K j z ≤ primitiveBase a K z := by
      exact mul_le_of_le_one_left (by unfold primitiveBase; positivity)
        (pow_le_one₀ (s_pos hz).le (s_lt_one hz).le)
    _ ≤ R K / π * (√z / (1 + z)) := mul_le_of_le_one_right (by positivity) he
    _ ≤ R K / π * (1 / √z) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = R K / π / √z := by ring

private theorem momentPrimitive_continuousAt (a K : ℝ) (j : ℕ) :
    ContinuousAt (momentPrimitive a K j) 0 := by
  unfold momentPrimitive primitiveBase s
  fun_prop (disch := norm_num)


/-- The recurrence (rec) for the moments, with the boundary case `a = 0`
included. -/
theorem moment_recurrence {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (j : ℕ) :
    (j + 1 : ℝ) * moment a K (j + 1) =
      (j + (1 / 2 : ℝ)) * moment a K j - (a * R K) * R K / √π +
      (a * R K) ^ 2 * ∑ i ∈ Finset.range (j + 1), moment a K i := by
  let x := a * R K
  let w (i : ℕ) (z : ℝ) := s z ^ i * lambdaDensity a K z
  let g (z : ℝ) :=
    (j + (1 / 2 : ℝ)) * w j z - (j + 1 : ℝ) * w (j + 1) z - gaussianTerm x (R K) z +
    x ^ 2 * ∑ i ∈ Finset.range (j+1), w i z
  have hderiv : ∀ z ∈ Ioi 0, HasDerivAt (momentPrimitive a K j) (g z) z := by
    intro z hz
    have hz' := mem_Ioi.mp hz
    have hgt : gaussianTerm x (R K) z = x ^ 2 * (1 + z) * lambdaDensity a K z := by
      unfold gaussianTerm lambdaDensity x
      field_simp
    convert hasDerivAt_momentPrimitive a K j hz' using 1
    dsimp only [g, w]
    rw [hgt, ← Finset.sum_mul, pow_succ]
    unfold x
    linear_combination (a * R K) ^ 2 * lambdaDensity a K z * s_sum hz' j
  have hi : ∀ i, IntegrableOn (w i) (Ioi 0) := integrableOn_moment ha hK
  have hgauss := integral_gaussianTerm (mul_nonneg ha (R_pos hK).le) (R_pos hK)
  have hsum : ∀ i ∈ Finset.range (j+1), Integrable (w i) (volume.restrict (Ioi 0)) :=
    fun i _ ↦ hi i
  have hi₀ := (hi j).const_mul (j + (1 / 2 : ℝ))
  have hi₁ := (hi (j+1)).const_mul (j + 1 : ℝ)
  have hi₂ := (integrable_finsetSum _ hsum).const_mul (x ^ 2)
  have hg : IntegrableOn g (Ioi 0) :=
    (((hi₀.sub' hi₁).sub' hgauss.1).fun_add hi₂)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (momentPrimitive_continuousAt a K j).continuousWithinAt hderiv hg
    (momentPrimitive_tendsto a hK j)
  have hzero : momentPrimitive a K j 0 = 0 := by simp [momentPrimitive, primitiveBase]
  rw [hzero, sub_zero] at h
  unfold g at h
  rw [integral_add ((hi₀.sub' hi₁).sub' hgauss.1) hi₂,
    integral_sub (hi₀.sub' hi₁) hgauss.1, integral_sub hi₀ hi₁,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum _ hsum,
    hgauss.2] at h
  unfold moment
  dsimp [x, w] at h
  linarith

end Vortex

end

