module

public import ExactIntegration.Comparison
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dependence on thickness and scattering length

Changing variables to `y = (a R₁)² z` writes the normalized comparison
threshold as an integral against a fixed probability density. This gives
a continuous, strictly increasing ratio and a unique positive crossing.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open TriangularVortexLattices

namespace Vortex

/-- The dimensionless coupling in the physical units of the paper. -/
def physicalB (a aS d : ℝ) : ℝ := 3 * √π * a * d / (aS + 2 * d)

def scatteringBoundary (a B : ℝ) : ℝ := 3 * √π * a / B - 2

def b₁Ratio (a : ℝ) : ℝ := √π * a / b₁ a

def rootParam (a y : ℝ) : ℝ := y / ((a * R 1) ^ 2 + y)

def rootDensity (y : ℝ) : ℝ := exp (-y) / (√π * √y)

def rootIntegrand (a y : ℝ) : ℝ :=
  (1 - rootParam a y) * C v (rootParam a y) * rootDensity y

theorem v_lt_half : v < 1 / 2 := by
  have hb : beta < 1 := by
    unfold beta
    nlinarith [Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)]
  rw [v, div_lt_iff₀ (by positivity)]
  linarith [Real.two_le_pi]

private theorem p_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : p x ≤ p y := by
  unfold p
  gcongr

theorem C_strictAntiOn : StrictAntiOn (C v) (Icc 0 1) := by
  intro x hx y hy hxy
  have hp := p_mono hx.1 hxy.le
  have hsmall : v - 1 + p y < 0 := by linarith [v_lt_half, p_le_sum hy.1 hy.2]
  have h₁ : x * (1 - x) * p x ≤ x * (1 - x) * p y :=
    mul_le_mul_of_nonneg_left hp (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
  have h₂ : (y - x) * (x + y - 1) * p y ≤ (y - x) * 1 * p y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [hx.2, hy.2]) (sub_nonneg.mpr hxy.le)) (p_nonneg hy.1)
  have h₃ := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hsmall
  unfold C
  linarith

theorem rootDensity_pos {y : ℝ} (hy : 0 < y) : 0 < rootDensity y := by
  unfold rootDensity
  positivity

theorem integral_rootDensity : (∫ y in Ioi (0 : ℝ), rootDensity y) = 1 := by
  conv_rhs => rw [← erfc_zero, erfc, ← integral_const_mul]
  rw [← integral_comp_rpow_Ioi_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu' := mem_Ioi.mp hu
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul,
    rootDensity, Real.sqrt_sq hu'.le]
  field_simp

theorem integrableOn_rootDensity : IntegrableOn rootDensity (Ioi 0) := by
  by_contra h
  have h' := integral_rootDensity
  rw [integral_undef h] at h'
  exact zero_ne_one h'

theorem rootParam_mem (a : ℝ) {y : ℝ} (hy : 0 < y) : rootParam a y ∈ Icc 0 1 :=
  ⟨div_nonneg hy.le (by positivity), (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left (sq_nonneg _))⟩

theorem rootIntegrand_bounds (a : ℝ) {y : ℝ} (hy : 0 < y) :
    0 ≤ rootIntegrand a y ∧ rootIntegrand a y ≤ rootDensity y := by
  obtain ⟨h₀,h₁⟩ := rootParam_mem a hy
  have hc := C_pos v_pos h₀ h₁
  have hc₁ : C v (rootParam a y) ≤ 1 := by
    simpa [C] using C_strictAntiOn.antitoneOn (left_mem_Icc.mpr zero_le_one)
      (rootParam_mem a hy) h₀
  have hd := (rootDensity_pos hy).le
  exact ⟨mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) hc.le) hd,
    mul_le_of_le_one_left hd ((mul_le_of_le_one_left hc.le (sub_le_self _ h₀)).trans hc₁)⟩

theorem integrableOn_rootIntegrand (a : ℝ) : IntegrableOn (rootIntegrand a) (Ioi 0) := by
  apply Integrable.mono' integrableOn_rootDensity
  · unfold rootIntegrand rootParam rootDensity C p
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  obtain ⟨h₀,h₁⟩ := rootIntegrand_bounds a hy
  rw [Real.norm_of_nonneg h₀]
  exact h₁

/-- Formula (root) for the first threshold, extended to zero thickness. -/
theorem b₁Ratio_eq_integral {a : ℝ} (ha : 0 ≤ a) :
    b₁Ratio a = ∫ y in Ioi (0 : ℝ), rootIntegrand a y := by
  rcases ha.eq_or_lt with h | ha
  · subst a
    have he : (∫ y in Ioi (0 : ℝ), rootIntegrand 0 y) =
        ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp [rootIntegrand, rootParam, (mem_Ioi.mp hy).ne']
    simp [b₁Ratio, he]
  have hR := R_pos (show (0 : ℝ) < 1 by norm_num)
  have hx := mul_pos ha hR
  have h := integral_comp_mul_left_Ioi' (rootIntegrand a) 0 (sq_pos_of_pos hx)
  rw [smul_eq_mul, mul_zero] at h
  rw [b₁Ratio, b₁, div_inv_eq_mul, ← h, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  have hz' := mem_Ioi.mp hz
  have hp : rootParam a ((a * R 1) ^ 2 * z) = s z := by
    unfold rootParam s
    rw [← mul_one_add]
    field_simp
  have hs : 1 - s z = 1 / (1 + z) := by
    unfold s
    field_simp
    ring
  dsimp only
  rw [rootIntegrand, hp, hs, rootDensity, lambdaDensity, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hx.le, neg_mul]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le, mul_comm]

private theorem integral_lt_of_lt_positive {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ y : ℝ, 0 < y → f y < g y) :
    (∫ y in Ioi (0 : ℝ), f y) < ∫ y in Ioi (0 : ℝ), g y := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (g - f) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact sub_nonneg.mpr (h y hy).le
  rw [← sub_pos, ← integral_sub' hg hf,
      setIntegral_pos_iff_support_of_nonneg_ae hnonneg (hg.sub hf),
      Set.inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support (g - f) from
        fun y hy ↦ (sub_pos.mpr (h y hy)).ne'), Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem b₁Ratio_strictMonoOn : StrictMonoOn b₁Ratio (Ici 0) := by
  intro a ha b hb hab
  rw [b₁Ratio_eq_integral ha, b₁Ratio_eq_integral hb]
  apply integral_lt_of_lt_positive (integrableOn_rootIntegrand _) (integrableOn_rootIntegrand _)
  intro y hy
  have hR := R_pos (show (0 : ℝ) < 1 by norm_num)
  have h : rootParam b y < rootParam a y := by
    apply div_lt_div_of_pos_left hy (by positivity)
    exact add_lt_add_left ((sq_lt_sq₀ (mul_nonneg ha hR.le) (mul_nonneg hb hR.le)).mpr
      (mul_lt_mul_of_pos_right hab hR)) _
  have ha' := rootParam_mem a hy
  have hb' := rootParam_mem b hy
  have hc := C_pos v_pos hb'.1 hb'.2
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (sub_lt_sub_left h 1)
      (C_strictAntiOn hb' ha' h).le (sub_nonneg.mpr ha'.2) hc) (rootDensity_pos hy)

theorem b₁Ratio_lt_one {a : ℝ} (ha : 0 ≤ a) : b₁Ratio a < 1 := by
  rw [b₁Ratio_eq_integral ha, ← integral_rootDensity]
  apply integral_lt_of_lt_positive (integrableOn_rootIntegrand _) integrableOn_rootDensity
  intro y hy
  have hs : 0 < rootParam a y := div_pos hy (by positivity)
  have hmem := rootParam_mem a hy
  have hc₁ : C v (rootParam a y) ≤ 1 := by
    simpa [C] using C_strictAntiOn.antitoneOn (left_mem_Icc.mpr zero_le_one) hmem hs.le
  have hc := C_pos v_pos hs.le hmem.2
  exact mul_lt_of_lt_one_left (rootDensity_pos hy)
    ((mul_lt_of_lt_one_left hc (sub_lt_self _ hs)).trans_le hc₁)

theorem sqrt_pi_mul_lt_b₁ {a : ℝ} (ha : 0 ≤ a) : √π * a < b₁ a :=
  (div_lt_one (b₁_pos ha)).mp (b₁Ratio_lt_one ha)

private theorem tendsto_rootIntegral {l : Filter ℝ} [l.IsCountablyGenerated] {f : ℝ → ℝ}
    (h : ∀ y : ℝ, 0 < y → Tendsto (fun a ↦ rootIntegrand a y) l (𝓝 (f y))) :
    Tendsto (fun a ↦ ∫ y in Ioi (0 : ℝ), rootIntegrand a y) l
      (𝓝 (∫ y in Ioi (0 : ℝ), f y)) := by
  refine tendsto_integral_filter_of_dominated_convergence rootDensity
    (Eventually.of_forall fun a ↦ (integrableOn_rootIntegrand a).aestronglyMeasurable)
    (Eventually.of_forall fun a ↦ ?_) integrableOn_rootDensity ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    obtain ⟨h₀,h₁⟩ := rootIntegrand_bounds a hy
    rw [Real.norm_of_nonneg h₀]
    exact h₁
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact h y hy

theorem continuousOn_b₁Ratio : ContinuousOn b₁Ratio (Ici 0) := by
  have h : Continuous (fun a ↦ ∫ y in Ioi (0 : ℝ), rootIntegrand a y) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply tendsto_rootIntegral (f := rootIntegrand a)
    intro y hy
    have hc : Continuous (fun b ↦ rootIntegrand b y) := by
      unfold rootIntegrand rootParam C p
      fun_prop (disch := intro b; positivity)
    exact hc.continuousAt
  exact h.continuousOn.congr (fun _ ha ↦ b₁Ratio_eq_integral ha)

theorem tendsto_b₁Ratio : Tendsto b₁Ratio atTop (𝓝 1) := by
  have h : Tendsto (fun a ↦ ∫ y in Ioi (0 : ℝ), rootIntegrand a y) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), rootDensity y)) := by
    apply tendsto_rootIntegral
    intro y hy
    have hp : Tendsto (fun a ↦ rootParam a y) atTop (𝓝 0) := by
      apply Tendsto.const_div_atTop
      exact tendsto_atTop_add_const_right _ y
        ((tendsto_id.atTop_mul_const (R_pos zero_lt_one)).atTop_pow₀ (by decide : 2 ≠ 0))
    have hc : Continuous (fun u ↦ (1 - u) * C v u * rootDensity y) := by
      unfold C p
      fun_prop
    simpa [C, rootIntegrand, Function.comp_def] using (hc.tendsto 0).comp hp
  rw [integral_rootDensity] at h
  exact h.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact (b₁Ratio_eq_integral ha).symm)

@[simp] theorem b₁Ratio_zero : b₁Ratio 0 = 0 := by simp [b₁Ratio]

theorem b₁Ratio_eq_iff {a : ℝ} (ha : 0 ≤ a) :
    b₁Ratio a = 2 / 3 ↔ b₁ a = 3 * √π / 2 * a := by
  rw [b₁Ratio, div_eq_iff (b₁_pos ha).ne']
  constructor <;> intro h <;> linarith

/-- The nonnegative-scattering crossing exists and is unique. -/
theorem existsUnique_thickness :
    ∃! a : ℝ, 0 < a ∧ b₁ a = 3 * √π / 2 * a := by
  obtain ⟨A, hA, hA'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (tendsto_b₁Ratio.eventually (lt_mem_nhds (show (2 : ℝ) / 3 < 1 by norm_num)))).exists
  obtain ⟨a, ha, hroot⟩ := intermediate_value_Icc hA.le
    (continuousOn_b₁Ratio.mono Icc_subset_Ici_self) (show (2 : ℝ) / 3 ∈ Icc (b₁Ratio 0)
      (b₁Ratio A) from ⟨by rw [b₁Ratio_zero]; norm_num, hA'.le⟩)
  have hap : 0 < a := by
    apply (b₁Ratio_strictMonoOn.lt_iff_lt self_mem_Ici ha.1).mp
    rw [b₁Ratio_zero, hroot]
    norm_num
  refine ⟨a, ⟨hap, (b₁Ratio_eq_iff ha.1).mp hroot⟩, ?_⟩
  rintro b ⟨hb, he⟩
  exact b₁Ratio_strictMonoOn.injOn hb.le ha.1 (((b₁Ratio_eq_iff hb.le).mpr he).trans hroot.symm)

/-- The unique positive solution denoted by `a₁⁺` in the paper. -/
def criticalThickness : ℝ := existsUnique_thickness.choose

theorem criticalThickness_pos : 0 < criticalThickness :=
  existsUnique_thickness.choose_spec.1.1

theorem b₁_criticalThickness : b₁ criticalThickness = 3 * √π / 2 * criticalThickness :=
  existsUnique_thickness.choose_spec.1.2

theorem b₁Ratio_criticalThickness : b₁Ratio criticalThickness = 2 / 3 :=
  (b₁Ratio_eq_iff criticalThickness_pos.le).mpr b₁_criticalThickness

theorem le_criticalThickness_iff {a : ℝ} (ha : 0 ≤ a) :
    a ≤ criticalThickness ↔ 3 * √π / 2 * a ≤ b₁ a := by
  rw [← b₁Ratio_strictMonoOn.le_iff_le ha criticalThickness_pos.le,
    b₁Ratio_criticalThickness, b₁Ratio, div_le_iff₀ (b₁_pos ha)]
  constructor <;> intro h <;> linarith

theorem physicalB_nonpos {a aS d : ℝ} (ha : 0 ≤ a) (hd : d ≤ 0) (hp : 0 < aS + 2*d) :
    physicalB a aS d ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd) hp.le

theorem physicalB_le_iff {a aS d B : ℝ} (hd : 0 < d) (hp : 0 < aS + 2*d) (hB : 0 < B) :
    physicalB a aS d ≤ B ↔ scatteringBoundary a B ≤ aS / d := by
  rw [physicalB, scatteringBoundary, div_le_iff₀ hp, le_div_iff₀ hd,
    sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hB]
  ring_nf

theorem physicalB_eq_iff {a aS d B : ℝ} (hd : 0 < d) (hp : 0 < aS + 2*d) (hB : 0 < B) :
    physicalB a aS d = B ↔ aS / d = scatteringBoundary a B := by
  rw [physicalB, scatteringBoundary, div_eq_iff hp.ne', div_eq_iff hd.ne',
    sub_mul, div_mul_eq_mul_div, eq_sub_iff_add_eq, eq_div_iff hB.ne']
  ring_nf
  exact eq_comm

theorem physicalB_lt_iff {a aS d B : ℝ} (hd : 0 < d) (hp : 0 < aS + 2*d) (hB : 0 < B) :
    B < physicalB a aS d ↔ aS / d < scatteringBoundary a B := by
  rw [← not_le, physicalB_le_iff hd hp hB, not_le]

theorem physicalB_le_linear {a aS d : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ aS) (hp : 0 < aS + 2*d) :
    physicalB a aS d ≤ 3 * √π / 2 * a := by
  rw [physicalB, div_le_iff₀ hp]
  linarith [mul_nonneg (show 0 ≤ 3 * √π * a by positivity) hs]

theorem physicalB_le_b₁_of_nonneg {a aS d : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ aS)
    (hp : 0 < aS + 2*d) (hh : a ≤ criticalThickness) :
    physicalB a aS d ≤ b₁ a :=
  (physicalB_le_linear ha hs hp).trans ((le_criticalThickness_iff ha).mp hh)

theorem physicalB_lt_b₁_of_ge_d {a aS d : ℝ} (ha : 0 ≤ a) (hs : d ≤ aS)
    (hp : 0 < aS + 2*d) : physicalB a aS d < b₁ a := by
  refine lt_of_le_of_lt ?_ (sqrt_pi_mul_lt_b₁ ha)
  rw [physicalB, div_le_iff₀ hp]
  linarith [mul_nonneg (show 0 ≤ √π * a by positivity) (sub_nonneg.mpr hs)]

theorem b₁_strictMonoOn : StrictMonoOn b₁ (Ici 0) := by
  intro a ha b hb hab
  rw [b₁, b₁, inv_lt_inv₀ (integral_C_pos ha zero_lt_one) (integral_C_pos hb zero_lt_one)]
  apply integral_lt_of_lt_positive (integral_C_moments hb zero_lt_one).1
    (integral_C_moments ha zero_lt_one).1
  intro z hz
  have hR := R_pos (show (0 : ℝ) < 1 by norm_num)
  have h := (sq_lt_sq₀ (mul_nonneg ha hR.le) (mul_nonneg hb hR.le)).mpr
    (mul_lt_mul_of_pos_right hab hR)
  apply mul_lt_mul_of_pos_left _ (C_pos v_pos (s_pos hz).le (s_lt_one hz).le)
  unfold lambdaDensity
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg h) hz)) hR) (by positivity)

theorem physicalB_lt_b₁_of_nonpos {a aS d : ℝ} (ha : 0 ≤ a) (hd : d ≤ 0)
    (hp : 0 < aS + 2*d) : physicalB a aS d < b₁ a :=
  lt_of_le_of_lt (physicalB_nonpos ha hd hp) (b₁_pos ha)

theorem tendsto_scatteringBoundary :
    Tendsto (fun a ↦ scatteringBoundary a (b₁ a)) atTop (𝓝 1) := by
  have h := (tendsto_b₁Ratio.const_mul 3).sub_const 2
  have he : (fun a ↦ scatteringBoundary a (b₁ a)) = (fun a ↦ 3 * b₁Ratio a - 2) := by
    funext a
    unfold scatteringBoundary b₁Ratio
    ring
  rw [he]
  norm_num at h
  exact h

theorem eventually_b₁_lt_physicalB {aS d : ℝ} (hd : 0 < d) (hp : 0 < aS + 2*d)
    (hs : aS < d) : ∀ᶠ a in atTop, b₁ a < physicalB a aS d := by
  have h := tendsto_scatteringBoundary.eventually (lt_mem_nhds ((div_lt_one hd).mpr hs))
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with a h' ha
  exact (physicalB_lt_iff hd hp (b₁_pos ha)).mpr h'

end Vortex

end

