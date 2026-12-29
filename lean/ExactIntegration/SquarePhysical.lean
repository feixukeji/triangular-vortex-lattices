import ExactIntegration.SquareProfile

/-!
# The second critical thickness

The comparison ratio for the square obeys the same integral identity as
the first ratio, with HΔ in place of C. The Gaussian density after scaling
is independent of thickness.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory SQ

namespace Vortex

def b₂Ratio (a : ℝ) : ℝ := √π * a / b₂ a

def squareIntegrand (a y : ℝ) : ℝ :=
  (1 - rootParam a y) * HΔ (rootParam a y) * rootDensity y

theorem rootParam_mem_Ioc (a : ℝ) {y : ℝ} (hy : 0 < y) :
    rootParam a y ∈ Ioc 0 1 :=
  ⟨div_pos hy (by positivity), (rootParam_mem a hy).2⟩

theorem squareIntegrand_bounds (a : ℝ) {y : ℝ} (hy : 0 < y) :
    0 ≤ squareIntegrand a y ∧ squareIntegrand a y ≤ rootDensity y := by
  have hm := rootParam_mem_Ioc a hy
  have hc := HΔ_pos hm
  have hd := (rootDensity_pos hy).le
  exact ⟨mul_nonneg (mul_nonneg (sub_nonneg.mpr hm.2) hc.le) hd,
    mul_le_of_le_one_left hd ((mul_le_of_le_one_left hc.le (sub_le_self _ hm.1.le)).trans
      (HΔ_le_one hm))⟩

theorem integrableOn_squareIntegrand (a : ℝ) : IntegrableOn (squareIntegrand a) (Ioi 0) := by
  apply Integrable.mono' integrableOn_rootDensity
  · have hr : ContinuousOn (rootParam a) (Ioi 0) := by
      intro y hy
      have h := mem_Ioi.mp hy
      have hc : ContinuousAt (rootParam a) y := by
        unfold rootParam
        fun_prop (disch := positivity)
      exact hc.continuousWithinAt
    have hh := HΔ_continuous.comp hr (fun _ hy => rootParam_mem_Ioc a hy)
    have hd : ContinuousOn rootDensity (Ioi 0) := by
      intro y hy
      have h := mem_Ioi.mp hy
      have hc : ContinuousAt rootDensity y := by
        unfold rootDensity
        fun_prop (disch := positivity)
      exact hc.continuousWithinAt
    exact (((continuousOn_const.sub hr).mul hh).mul hd).aestronglyMeasurable measurableSet_Ioi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  obtain ⟨h₀,h₁⟩ := squareIntegrand_bounds a hy
  rw [Real.norm_of_nonneg h₀]
  exact h₁

/-- The second instance of (root), including the endpoint a = 0. -/
theorem b₂Ratio_eq_integral {a : ℝ} (ha : 0 ≤ a) :
    b₂Ratio a = ∫ y in Ioi (0 : ℝ), squareIntegrand a y := by
  rcases ha.eq_or_lt with h | ha
  · subst a
    have he : (∫ y in Ioi (0 : ℝ), squareIntegrand 0 y) =
        ∫ _ in Ioi (0 : ℝ), (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp [squareIntegrand, rootParam, (mem_Ioi.mp hy).ne']
    simp [b₂Ratio, he]
  have hR := R_pos (show (0 : ℝ) < 1 by norm_num)
  have hx := mul_pos ha hR
  have h := integral_comp_mul_left_Ioi' (squareIntegrand a) 0 (sq_pos_of_pos hx)
  rw [smul_eq_mul, mul_zero] at h
  rw [b₂Ratio, div_eq_mul_inv, ← (eval_HΔ ha.le).2, ← h, ← integral_const_mul, ← integral_const_mul]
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
  rw [squareIntegrand, hp, hs, rootDensity, lambdaDensity, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hx.le, neg_mul]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le, mul_comm]

private theorem square_integral_lt {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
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

theorem b₂Ratio_strictMonoOn : StrictMonoOn b₂Ratio (Ici 0) := by
  intro a ha b hb hab
  rw [b₂Ratio_eq_integral ha, b₂Ratio_eq_integral hb]
  apply square_integral_lt (integrableOn_squareIntegrand _) (integrableOn_squareIntegrand _)
  intro y hy
  have hR := R_pos (show (0 : ℝ) < 1 by norm_num)
  have h : rootParam b y < rootParam a y := by
    apply div_lt_div_of_pos_left hy (by positivity)
    exact add_lt_add_left ((sq_lt_sq₀ (mul_nonneg ha hR.le) (mul_nonneg hb hR.le)).mpr
      (mul_lt_mul_of_pos_right hab hR)) _
  have ha' := rootParam_mem_Ioc a hy
  have hb' := rootParam_mem_Ioc b hy
  have hc := HΔ_pos hb'
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (sub_lt_sub_left h 1)
      (HΔ_strictAnti hb' ha' h).le (sub_nonneg.mpr ha'.2) hc) (rootDensity_pos hy)

private theorem tendsto_squareIntegral {l : Filter ℝ} [l.IsCountablyGenerated] {f : ℝ → ℝ}
    (h : ∀ y : ℝ, 0 < y → Tendsto (fun a ↦ squareIntegrand a y) l (𝓝 (f y))) :
    Tendsto (fun a ↦ ∫ y in Ioi (0 : ℝ), squareIntegrand a y) l
      (𝓝 (∫ y in Ioi (0 : ℝ), f y)) := by
  refine tendsto_integral_filter_of_dominated_convergence rootDensity
    (Eventually.of_forall fun a ↦ (integrableOn_squareIntegrand a).aestronglyMeasurable)
    (Eventually.of_forall fun a ↦ ?_) integrableOn_rootDensity ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    obtain ⟨h₀,h₁⟩ := squareIntegrand_bounds a hy
    rw [Real.norm_of_nonneg h₀]
    exact h₁
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact h y hy

theorem continuousOn_b₂Ratio : ContinuousOn b₂Ratio (Ici 0) := by
  have h : Continuous (fun a ↦ ∫ y in Ioi (0 : ℝ), squareIntegrand a y) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply tendsto_squareIntegral (f := squareIntegrand a)
    intro y hy
    have hr : Continuous (fun b => rootParam b y) := by
      unfold rootParam
      fun_prop (disch := intro b; positivity)
    have hH := HΔ_continuous.comp_continuous hr (fun b => rootParam_mem_Ioc b hy)
    exact (((continuous_const.sub hr).mul hH).mul continuous_const).continuousAt
  exact h.continuousOn.congr (fun _ ha ↦ b₂Ratio_eq_integral ha)

theorem tendsto_b₂Ratio : Tendsto b₂Ratio atTop (𝓝 1) := by
  have h : Tendsto (fun a ↦ ∫ y in Ioi (0 : ℝ), squareIntegrand a y) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), rootDensity y)) := by
    apply tendsto_squareIntegral
    intro y hy
    have hp : Tendsto (fun a ↦ rootParam a y) atTop (𝓝 0) := by
      apply Tendsto.const_div_atTop
      exact tendsto_atTop_add_const_right _ y
        ((tendsto_id.atTop_mul_const (R_pos zero_lt_one)).atTop_pow₀ (by decide : 2 ≠ 0))
    have hp' : Tendsto (fun a => rootParam a y) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp
        (Eventually.of_forall fun a => (rootParam_mem_Ioc a hy).1)
    have h := ((hp.const_sub 1).mul (HΔ_tendsto_zero_right.comp hp')).mul_const (rootDensity y)
    simpa only [squareIntegrand, Function.comp_def,sub_zero,one_mul] using h
  rw [integral_rootDensity] at h
  exact h.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact (b₂Ratio_eq_integral ha).symm)

@[simp] theorem b₂Ratio_zero : b₂Ratio 0 = 0 := by simp [b₂Ratio]

theorem b₂Ratio_eq_iff {a : ℝ} (ha : 0 ≤ a) :
    b₂Ratio a = 2 / 3 ↔ b₂ a = 3 * √π / 2 * a := by
  rw [b₂Ratio, div_eq_iff (b₂_pos ha).ne']
  constructor <;> intro h <;> linarith

/-- The nonnegative-scattering crossing exists and is unique. -/
theorem existsUnique_second_thickness :
    ∃! a : ℝ, 0 < a ∧ b₂ a = 3 * √π / 2 * a := by
  obtain ⟨A, hA, hA'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (tendsto_b₂Ratio.eventually (lt_mem_nhds (show (2 : ℝ) / 3 < 1 by norm_num)))).exists
  obtain ⟨a, ha, hroot⟩ := intermediate_value_Icc hA.le
    (continuousOn_b₂Ratio.mono Icc_subset_Ici_self) (show (2 : ℝ) / 3 ∈ Icc (b₂Ratio 0)
      (b₂Ratio A) from ⟨by rw [b₂Ratio_zero]; norm_num, hA'.le⟩)
  have hap : 0 < a := by
    apply (b₂Ratio_strictMonoOn.lt_iff_lt self_mem_Ici ha.1).mp
    rw [b₂Ratio_zero, hroot]
    norm_num
  refine ⟨a, ⟨hap, (b₂Ratio_eq_iff ha.1).mp hroot⟩, ?_⟩
  rintro b ⟨hb, he⟩
  exact b₂Ratio_strictMonoOn.injOn hb.le ha.1 (((b₂Ratio_eq_iff hb.le).mpr he).trans hroot.symm)

/-- The unique positive solution denoted by `a₂⁺` in the paper. -/
def criticalThickness₂ : ℝ := existsUnique_second_thickness.choose

theorem criticalThickness₂_pos : 0 < criticalThickness₂ :=
  existsUnique_second_thickness.choose_spec.1.1

theorem b₂_criticalThickness₂ : b₂ criticalThickness₂ = 3 * √π / 2 * criticalThickness₂ :=
  existsUnique_second_thickness.choose_spec.1.2

theorem b₂Ratio_criticalThickness₂ : b₂Ratio criticalThickness₂ = 2 / 3 :=
  (b₂Ratio_eq_iff criticalThickness₂_pos.le).mpr b₂_criticalThickness₂

theorem le_criticalThickness₂_iff {a : ℝ} (ha : 0 ≤ a) :
    a ≤ criticalThickness₂ ↔ 3 * √π / 2 * a ≤ b₂ a := by
  rw [← b₂Ratio_strictMonoOn.le_iff_le ha criticalThickness₂_pos.le,
    b₂Ratio_criticalThickness₂, b₂Ratio, div_le_iff₀ (b₂_pos ha)]
  constructor <;> intro h <;> linarith


theorem physical_square_crossing (us : State squareTorus) (ut : State triTorus)
    {a aS d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hp : 0 < aS + 2*d) :
    (energy a (physicalB a aS d) us < energy a (physicalB a aS d) ut ↔
        aS / d < scatteringBoundary a (b₂ a)) ∧
      (energy a (physicalB a aS d) us = energy a (physicalB a aS d) ut ↔
        aS / d = scatteringBoundary a (b₂ a)) :=
  ⟨(square_crossing us ut ha _).2.1.trans (physicalB_lt_iff hd hp (b₂_pos ha)),
    (square_crossing us ut ha _).1.trans (physicalB_eq_iff hd hp (b₂_pos ha))⟩

theorem physical_square_zero_scattering_iff (us : State squareTorus) (ut : State triTorus)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    energy a (physicalB a 0 d) us < energy a (physicalB a 0 d) ut ↔
      criticalThickness₂ < a := by
  have he : physicalB a 0 d = 3 * √π / 2 * a := by
    rw [physicalB, zero_add]
    field_simp
  rw [(square_crossing us ut ha _).2.1, he, ← not_le, ← le_criticalThickness₂_iff ha, not_le]

theorem criticalThickness_lt_second : criticalThickness < criticalThickness₂ := by
  refine (b₂Ratio_strictMonoOn.lt_iff_lt criticalThickness_pos.le criticalThickness₂_pos.le).mp ?_
  rw [b₂Ratio_criticalThickness₂, b₂Ratio, div_lt_iff₀ (b₂_pos criticalThickness_pos.le)]
  linarith [b₁_lt_b₂ criticalThickness_pos.le, b₁_criticalThickness]

end Vortex
