import SQ.Radial

/-!
# Fourier pairs from continuous and discrete Gaussian spectra

The spectral measure can be infinite. Only the absolute integrability of
the coefficient and the uniform width bounds are needed. This covers
both integrals over a frequency band and sums with ℓ¹ coefficients.
The Fourier identity is proved on the same Euclidean plane and with the
same convention as SQ.RadialPair.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open SQ MeasureTheory Set Filter Topology
open scoped Real FourierTransform ComplexConjugate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Physical widths are βz when the radial argument in the paper is t = βr². -/
structure Spectrum (μ : Measure α) where
  weight : α → ℂ
  width : α → ℂ
  integrable : Integrable weight μ
  measurable : Measurable width
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  re_lower : ∀ y, lower ≤ (width y).re
  norm_upper : ∀ y, ‖width y‖ ≤ upper

namespace Spectrum

def wave (b : ℂ) (s : ℝ) := Complex.exp (-(π:ℂ)*b*s)

variable (F : Spectrum μ)

def profile (s : ℝ) := ∫ y, F.weight y * wave (F.width y) s ∂μ

def mass := ∫ y, ‖F.weight y‖ ∂μ

theorem mass_nonneg : 0 ≤ F.mass := integral_nonneg fun _ => norm_nonneg _

theorem width_pos (y : α) : 0 < (F.width y).re := F.lower_pos.trans_le (F.re_lower y)

theorem width_norm (y : α) : F.lower ≤ ‖F.width y‖ :=
  (F.re_lower y).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem inv_bound (y : α) : ‖(F.width y)⁻¹‖ ≤ F.lower⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ F.lower_pos (F.width_norm y)

/-- In two dimensions, the Fourier transform sends widths b to 1/b and
multiplies each coefficient by 1/b. -/
def dual : Spectrum μ where
  width y := (F.width y)⁻¹
  weight y := (F.width y)⁻¹ * F.weight y
  integrable := F.integrable.bdd_mul F.measurable.inv.aestronglyMeasurable
    (Eventually.of_forall F.inv_bound)
  measurable := F.measurable.inv
  lower := F.lower / F.upper^2
  upper := F.lower⁻¹
  lower_pos := div_pos F.lower_pos (pow_pos F.upper_pos _)
  upper_pos := inv_pos.mpr F.lower_pos
  re_lower y := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
    have h := F.lower_pos.trans_le (F.width_norm y)
    exact div_le_div₀ (F.width_pos y).le (F.re_lower y) (pow_pos h _)
      (pow_le_pow_left₀ h.le (F.norm_upper y) _)
  norm_upper := F.inv_bound

theorem norm_wave (b : ℂ) (s : ℝ) : ‖wave b s‖ = Real.exp (-π*b.re*s) := by
  rw [wave, Complex.norm_exp]
  simp [Complex.mul_re]

theorem wave_le (y : α) {s : ℝ} (hs : 0 ≤ s) :
    ‖wave (F.width y) s‖ ≤ Real.exp (-(π*F.lower)*s) := by
  rw [norm_wave, Real.exp_le_exp, ← neg_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left (F.re_lower y) (neg_nonpos.mpr Real.pi_pos.le)) hs

theorem profile_norm {s : ℝ} (hs : 0 ≤ s) :
    ‖F.profile s‖ ≤ F.mass * Real.exp (-(π*F.lower)*s) := by
  unfold profile mass
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (F.integrable.norm.mul_const _)
  exact Eventually.of_forall fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (F.wave_le y hs) (norm_nonneg _)

theorem decay : ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → |(F.profile s).re| ≤ C / (1+s)^2 := by
  obtain ⟨C,h⟩ := exp_le_quad (mul_pos Real.pi_pos F.lower_pos)
  refine ⟨F.mass*C, fun s hs => ?_⟩
  rw [mul_div_assoc]
  exact (Complex.abs_re_le_norm _).trans ((F.profile_norm hs).trans
    (mul_le_mul_of_nonneg_left (h s hs) F.mass_nonneg))

theorem local_bound (y : α) {t R : ℝ} (ht : |t| ≤ R) :
    ‖F.weight y * wave (F.width y) t‖ ≤ ‖F.weight y‖ * Real.exp (π*F.upper*R) := by
  rw [norm_mul, norm_wave]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (F.width_pos y)]
  have h := (le_abs_self _).trans ((Complex.abs_re_le_norm (F.width y)).trans (F.norm_upper y))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h Real.pi_pos.le) ht (abs_nonneg _)
    (mul_pos Real.pi_pos F.upper_pos).le

theorem integrable_at (t : ℝ) :
    Integrable (fun y => F.weight y * wave (F.width y) t) μ :=
  (F.integrable.norm.mul_const (Real.exp (π*F.upper*|t|))).mono'
    (F.integrable.aestronglyMeasurable.mul
      (((measurable_const.mul F.measurable).mul measurable_const).cexp.aestronglyMeasurable))
    (Eventually.of_forall fun y => F.local_bound y le_rfl)

theorem continuous_profile : Continuous F.profile := by
  rw [continuous_iff_continuousAt]
  intro s
  refine continuousAt_of_dominated
    (F := fun t y => F.weight y * wave (F.width y) t)
    (bound := fun y => ‖F.weight y‖ * Real.exp (π*F.upper*(|s|+1))) ?_ ?_
    (F.integrable.norm.mul_const _) ?_
  · exact Eventually.of_forall fun t => F.integrable.aestronglyMeasurable.mul
      (((measurable_const.mul F.measurable).mul measurable_const).cexp.aestronglyMeasurable)
  · have ha : ∀ᶠ t in 𝓝 s, |t| < |s|+1 :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [ha] with t ht
    exact Eventually.of_forall fun y => F.local_bound y ht.le
  · refine Eventually.of_forall fun y => ?_
    unfold wave
    fun_prop

theorem integrable_profile : Integrable (fun x : Plane => F.profile (‖x‖ ^ 2)) := by
  refine ((integrable_gaussian_plane (mul_pos Real.pi_pos F.lower_pos)).const_mul F.mass).mono'
    (F.continuous_profile.comp (by fun_prop : Continuous fun x : Plane => ‖x‖ ^ 2)).aestronglyMeasurable
    (Eventually.of_forall fun x => F.profile_norm (sq_nonneg _))


private def phase (ξ x : Plane) : ℂ := Complex.exp ((-2 * π * inner ℝ x ξ : ℝ) * Complex.I)

private theorem phase_continuous (ξ : Plane) : Continuous (phase ξ) := by
  unfold phase
  fun_prop

private theorem norm_phase (ξ x : Plane) : ‖phase ξ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_neg (ξ x : Plane) : phase ξ (-x) = conj (phase ξ x) := by
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_neg_left]
  congr 1
  push_cast
  ring

private theorem phase_formula (f : Plane → ℂ) (ξ : Plane) :
    𝓕 f ξ = ∫ x, phase ξ x * f x := by
  rw [Real.fourier_eq']
  rfl

/-- The (gauss) transform rule, with no restriction on the imaginary part. -/
theorem fourier_wave {b : ℂ} (hb : 0 < b.re) (ξ : Plane) :
    𝓕 (fun x : Plane => wave b (‖x‖ ^ 2)) ξ = b⁻¹ * wave b⁻¹ (‖ξ‖ ^ 2) := by
  have hp : 0 < ((π:ℂ)*b).re := by simpa [Complex.mul_re] using mul_pos Real.pi_pos hb
  have he (x : Plane) : wave b (‖x‖ ^ 2) =
      Complex.exp (-((π:ℂ)*b) * (‖x‖:ℂ)^2) := by
    rw [wave, Complex.ofReal_pow, neg_mul]
  simp_rw [he]
  rw [fourier_cgaussian hp]
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  rw [div_mul_cancel_left₀ hπ, wave, Complex.ofReal_pow]
  congr 2
  field_simp

private theorem joint (ξ : Plane) : Integrable
    (Function.uncurry fun y x => F.weight y * (phase ξ x * wave (F.width y) (‖x‖^2)))
    (μ.prod volume) := by
  refine (F.integrable.norm.mul_prod
    (integrable_gaussian_plane (mul_pos Real.pi_pos F.lower_pos))).mono' ?_ ?_
  · have hm : Measurable fun p : α × Plane => wave (F.width p.1) (‖p.2‖^2) := by
      unfold wave
      have h : Measurable fun p : α × Plane => F.width p.1 := F.measurable.comp measurable_fst
      fun_prop
    exact F.integrable.aestronglyMeasurable.comp_fst.mul
      ((((phase_continuous ξ).measurable.comp measurable_snd).aestronglyMeasurable).mul
        hm.aestronglyMeasurable)
  · refine Eventually.of_forall fun p => ?_
    simp only [Function.uncurry, norm_mul, norm_phase, one_mul]
    exact mul_le_mul_of_nonneg_left (F.wave_le _ (sq_nonneg _)) (norm_nonneg _)

variable [SFinite μ]

theorem fourier_profile (ξ : Plane) :
    𝓕 (fun x : Plane => F.profile (‖x‖^2)) ξ = F.dual.profile (‖ξ‖^2) := by
  rw [phase_formula]
  calc
    _ = ∫ x : Plane, ∫ y, F.weight y * (phase ξ x * wave (F.width y) (‖x‖^2)) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [profile, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_left_comm _ _ _)
    _ = _ := by
      rw [← integral_integral_swap (F.joint ξ)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have h := fourier_wave (F.width_pos y) ξ
      rw [phase_formula] at h
      dsimp only
      rw [integral_const_mul, h]
      change _ = ((F.width y)⁻¹ * F.weight y) * wave (F.width y)⁻¹ (‖ξ‖^2)
      ring


private theorem phase_int (f : Plane → ℂ) (hf : Integrable f) (ξ : Plane) :
    Integrable (fun x => phase ξ x * f x) :=
  hf.bdd_mul (phase_continuous ξ).aestronglyMeasurable
    (Eventually.of_forall fun x => (norm_phase ξ x).le)

private theorem realpart_id (z : ℂ) : (z.re:ℂ) = (z + conj z) / 2 := by
  rw [Complex.add_conj]
  push_cast
  ring

/-- Real parts commute with this transform on even integrable functions. -/
theorem fourier_realpart {f : Plane → ℂ} (hf : Integrable f)
    (he : ∀ x : Plane, f (-x) = f x) (ξ : Plane) :
    𝓕 (fun x => ((f x).re:ℂ)) ξ = ((𝓕 f ξ).re : ℂ) := by
  have hc : Integrable (fun x => conj (f x)) :=
    hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
      hf.aestronglyMeasurable) (Eventually.of_forall fun x => by simp)
  have hconj : (∫ x, phase ξ x * conj (f x)) = conj (∫ x, phase ξ x * f x) := by
    rw [← integral_neg_eq_self (fun x => phase ξ x * conj (f x)) volume, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [phase_neg, he, map_mul])
  rw [phase_formula, phase_formula, realpart_id]
  calc
    _ = ∫ x, (phase ξ x * f x + phase ξ x * conj (f x)) / 2 := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [realpart_id]
      ring
    _ = _ := by
      rw [integral_div, integral_add (phase_int f hf ξ) (phase_int _ hc ξ), hconj]

/-- The complete real radial Fourier pair, ready for Poisson summation. -/
def radialPair : RadialPair where
  f s := (F.profile s).re
  g s := (F.dual.profile s).re
  cont_f := Complex.continuous_re.comp F.continuous_profile
  cont_g := Complex.continuous_re.comp F.dual.continuous_profile
  decay_f := F.decay
  decay_g := F.dual.decay
  fourier ξ := by
    rw [fourier_realpart F.integrable_profile (fun x => by simp), F.fourier_profile]

theorem pair_summable (B : Module.Basis (Fin 2) ℝ Plane) (x : Plane) :
    Summable (fun k : Fin 2 → ℤ => (F.profile (‖x + lvec B k‖ ^ 2)).re) ∧
    Summable (fun k : Fin 2 → ℤ => (F.dual.profile (‖dvec B k‖ ^ 2)).re) :=
  ⟨F.radialPair.summable_shift B x, F.radialPair.summable_dual B⟩


section Countable

variable [Countable α] [MeasurableSingletonClass α]

/-- Discrete ℓ¹ coefficient sequences, including finite exponential sums. -/
def sequence (a b : α → ℂ) (ha : Summable (fun i => ‖a i‖))
    {l u : ℝ} (hl : 0 < l) (hu : 0 < u) (hr : ∀ i, l ≤ (b i).re)
    (hb : ∀ i, ‖b i‖ ≤ u) : Spectrum (Measure.count : Measure α) where
  weight := a
  width := b
  integrable := integrable_count_iff.mpr ha
  measurable := measurable_of_countable _
  lower := l
  upper := u
  lower_pos := hl
  upper_pos := hu
  re_lower := hr
  norm_upper := hb

variable (G : Spectrum (Measure.count : Measure α))

omit [Countable α] in
theorem summable_at (s : ℝ) : Summable (fun y => ‖G.weight y * wave (G.width y) s‖) :=
  integrable_count_iff.mp (G.integrable_at s)

theorem profile_tsum (s : ℝ) :
    G.profile s = ∑' y, G.weight y * wave (G.width y) s := by
  simpa [profile, measureReal_def] using integral_countable (G.integrable_at s)

theorem fourier_tsum (ξ : Plane) :
    𝓕 (fun x : Plane => ∑' y, G.weight y * wave (G.width y) (‖x‖^2)) ξ =
      ∑' y, (G.width y)⁻¹ * G.weight y * wave (G.width y)⁻¹ (‖ξ‖^2) := by
  simp_rw [← G.profile_tsum]
  rw [G.fourier_profile, G.dual.profile_tsum]
  rfl

end Countable

end Spectrum

end
end TriangularVortexLattices.ExactCertificates
