import ExactCertificates.Inverse

/-!
# Common analytic bounds for every interpolation column

The local derivative estimate is uniform in the center and the pole
order. The bound on the positive axis is independent of t and becomes
a Gaussian bound when restoring the radial normalization.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open MeasureTheory SQ Spectrum
open scoped Real FourierTransform

namespace Interpolation

open Pole

def restore (f : ℝ → ℝ) (s : ℝ) := Real.exp (-(π*h)*(beta*s)) * f (beta*s)

def FourierRelated (f g : ℝ → ℝ) : Prop :=
  ∀ ξ : Plane, 𝓕 (fun x : Plane => (restore f (‖x‖^2) : ℂ)) ξ =
    (restore g (‖ξ‖^2) : ℂ)

structure Controlled (f : ℝ → ℝ) : Prop where
  smooth : ∀ k : ℕ, ContDiff ℝ k f
  local_bound : ∀ (k : ℕ) {t R : ℝ}, |t| ≤ R →
    |iteratedDeriv k f t| ≤ 14^k * 408 * Real.exp (14*R)
  positive_bound : ∀ {t : ℝ}, 0 ≤ t → |f t| ≤ 408

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem restore_normalized (F : Spectrum μ) (s : ℝ) :
    restore F.normalized.profile s = (F.profile s).re := by
  rw [restore, F.normalized_eq, mul_div_cancel_left₀ _ beta_pos.ne',
    ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

theorem spectrum_fourier [SFinite μ] (F : Spectrum μ) :
    FourierRelated F.normalized.profile F.dual.normalized.profile := by
  intro ξ
  simp only [restore_normalized]
  exact F.radialPair.fourier ξ

private theorem spectrum_control (F : Spectrum μ) (hm : F.mass ≤ 408)
    (hu : F.upper ≤ (beta*h)⁻¹) (hr : ∀ y, (rate (F.width y)).re ≤ 0) :
    Controlled F.normalized.profile := by
  have hb : F.normalized.bound ≤ 14 :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hu beta_pos.le))
      Real.pi_pos.le).trans transform_rate
  refine ⟨F.normalized.smooth, ?_, ?_⟩
  · intro k t R ht
    rw [Waves.iterated]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hc : F.normalized.absMoment k ≤ 14^k * 408 := by
      apply (F.normalized.absMoment_bound _).trans
      rw [normalized_mass]
      exact mul_le_mul (pow_le_pow_left₀ F.normalized.nonneg hb _) hm F.mass_nonneg (by positivity)
    refine le_trans ?_ (mul_le_mul hc
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb ((abs_nonneg _).trans ht)))
      (Real.exp_pos _).le (by positivity))
    rw [Waves.moment, Waves.absMoment, ← integral_mul_const]
    exact norm_integral_le_of_norm_le ((F.normalized.coeff_int k).norm.mul_const _)
      (Filter.Eventually.of_forall fun y => F.normalized.term_local k y ht)
  · intro t ht
    have he := F.normalized.derivative_bound 0 (c := 0)
      (fun y => by rw [neg_zero]; exact hr y) ht
    rw [iteratedDeriv_zero, normalized_mass, neg_zero, zero_mul, Real.exp_zero, mul_one] at he
    exact he.trans hm

private theorem spectrum_pair_control (F : Spectrum μ) (hm : F.mass ≤ 120)
    (hl : beta*h ≤ F.lower) (hu : F.upper ≤ 1)
    (hr : ∀ y, (rate (F.width y)).re ≤ 0)
    (hd : ∀ y, (rate (F.width y)⁻¹).re ≤ 0) :
    Controlled F.normalized.profile ∧ Controlled F.dual.normalized.profile := by
  have hh := mul_pos beta_pos (by norm_num [h] : 0 < h)
  have hu' : (1:ℝ) ≤ (beta*h)⁻¹ := by
    rw [← one_div, le_div_iff₀ hh, h]
    linarith [beta_bounds.2]
  have hl' := inv_anti₀ hh hl
  have hm' := F.dual_mass.trans (mul_le_mul (hl'.trans normalization_amplitude) hm
    F.mass_nonneg (by norm_num))
  exact ⟨spectrum_control _ (hm.trans (by norm_num)) (hu.trans hu') hr,
    spectrum_control _ (hm'.trans (by norm_num)) hl' hd⟩

private theorem pole_control (j : Pole.Order) (n : ℤ) :
    Controlled (poleColumn j n) ∧ Controlled (poleDual j n) := by
  apply spectrum_pair_control (poleBand j n).spectrum (pole_mass j n) le_rfl le_rfl
  · intro y
    change (rate (bandWidth (freq y))).re ≤ _
    simp [direct_rate, Complex.mul_re, Complex.mul_im]
  · intro y
    exact (transform_decay (freq_bounds y)).trans (by norm_num)

section
attribute [local instance] Expansion.finiteMeasure Expansion.finiteSingleton

private theorem core_control {ι : Type} [Fintype ι] (E : Expansion ι) (hm : E.mass ≤ 120) :
    Controlled E.coreDirect ∧ Controlled E.coreDual := by
  apply spectrum_pair_control E.coreSpectrum (E.coreSpectrum_mass.trans_le hm) _ le_rfl
  · intro i
    exact (coreRate_decay _).trans (by norm_num)
  · intro i
    exact (coreDual_decay (E.nonneg i) (E.upper i)).trans (by norm_num)
  · exact mul_le_mul_of_nonneg_left (by norm_num [H,h] : h ≤ H) beta_pos.le

private theorem core_fourier {ι : Type} [Fintype ι] (E : Expansion ι) :
    FourierRelated E.coreDirect E.coreDual := spectrum_fourier E.coreSpectrum

end

theorem column_control (n : ℤ) (b : Bool) :
    Controlled (direct n b) ∧ Controlled (dual n b) := by
  unfold direct dual
  split_ifs
  · cases b
    · exact core_control _ (double_mass_le n)
    · exact core_control _ (simple_mass_le n)
  · exact pole_control _ _

theorem column_fourier (n : ℤ) (b : Bool) : FourierRelated (direct n b) (dual n b) := by
  unfold direct dual
  split_ifs
  · cases b
    · exact core_fourier (doubleExpansion n)
    · exact core_fourier (simpleExpansion n)
  · exact spectrum_fourier (poleBand (order b) n).spectrum

end Interpolation
end
end TriangularVortexLattices.ExactCertificates
