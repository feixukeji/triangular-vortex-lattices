import ExactEnergy.RepulsiveBound

/-!
# The prescribed free columns in §8

The undamped normalized background is itself a finite Gaussian spectrum.
The pole at zero in the bilateral problem uses the wider Gaussian, while
the scalar problem uses the two nonperiodic origin columns.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

open MeasureTheory Pole

theorem signed_spectrum {α : Type} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    (F : Spectrum μ) (σ : ℝ) :
    Signed σ (signed σ F.normalized.profile F.dual.normalized.profile) := by
  refine ⟨(F.normalized.smooth 2).add (contDiff_const.mul (F.dual.normalized.smooth 2)),
    F.radialPair,Generated.spectrum F,fun x => ?_⟩
  rw [show restore (signed σ F.normalized.profile F.dual.normalized.profile) x =
    restore F.normalized.profile x + σ * restore F.dual.normalized.profile x by
      unfold restore signed; ring,restore_normalized,restore_normalized]
  rfl

attribute [local instance] Expansion.finiteMeasure Expansion.finiteSingleton

def backgroundBand : Band (Measure.count : Measure (Fin 16)) where
  weight := periodicExpansion.a
  freq := periodicExpansion.u
  integrable := integrable_count_iff.mpr (hasSum_fintype _).summable
  measurable := measurable_of_countable _
  bound i := by rw [abs_of_nonneg (periodicExpansion.nonneg i)]; exact periodicExpansion.upper i

def backgroundDual := backgroundBand.spectrum.dual.normalized.profile

theorem background_direct : backgroundBand.spectrum.normalized.profile = periodicProduct := by
  funext t
  rw [Waves.profile,Waves.moment,integral_count,← periodicExpansion_value,Expansion.value_eq]
  apply congrArg Complex.re
  unfold Expansion.cvalue
  apply Finset.sum_congr rfl
  intro i _
  rw [Waves.term,Waves.coeff,pow_zero,one_mul]
  change periodicExpansion.a i * Complex.exp
      (Spectrum.rate (bandWidth (periodicExpansion.u i)) * t) = _
  rw [direct_rate]
  unfold phase
  rw [mul_right_comm (π:ℂ) _ Complex.I]

theorem background_mass : backgroundBand.spectrum.mass ≤ 240 := by
  have hc : (∑ k : Fin 16, (|coeffA k| + |coeffB k|)) ≤ (240:ℤ) := by decide +kernel
  have hc' := Int.cast_le (R:=ℝ) |>.mpr hc
  push_cast at hc'
  rw [Spectrum.mass,integral_count]
  apply le_trans _ hc'
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖(coeffA i:ℂ) + coeffB i * Pole.w‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_mul,Pole.w,norm_pow,r,z,norm_phase,one_pow,mul_one,Complex.norm_intCast,
    Complex.norm_intCast]

theorem background_smooth (k : ℕ) : ContDiff ℝ k backgroundDual :=
  backgroundBand.spectrum.dual.normalized.smooth k

theorem background_derivative (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv k backgroundDual t| ≤ 14^k * 816 * Real.exp (-(69/100)*t) := by
  apply (backgroundBand.dual_derivative k ht).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [background_mass]) (by positivity))
    (Real.exp_pos _).le

theorem signed_background (σ : ℝ) : Signed σ (signed σ periodicProduct backgroundDual) := by
  rw [← background_direct]
  exact signed_spectrum _ σ

theorem signed_expansion {ι : Type} [Fintype ι] (E : Expansion ι) (σ : ℝ) :
    Signed σ (signed σ E.coreDirect E.coreDual) :=
  signed_spectrum E.coreSpectrum σ

theorem signed_origin (σ : ℝ) :
    Signed σ (signed σ (periodicDirect .double 0) (periodicDual .double 0)) :=
  signed_expansion (doubleExpansion (0:ℤ)) σ

theorem signed_pole (σ : ℝ) (j : Pole.Order) (n : ℤ) :
    Signed σ (signed σ (poleColumn j n) (poleDual j n)) :=
  signed_spectrum (poleBand j n).spectrum σ

structure Free where
  background : ℝ
  periodic : ℝ
  doublePole : ℝ
  simplePole : ℝ

def Free.wave (b : Free) (σ : ℝ) : ℝ → ℝ :=
  (fun t => b.background * signed σ periodicProduct backgroundDual t) +
  (fun t => b.periodic * signed σ (periodicDirect .double 0) (periodicDual .double 0) t) +
  (fun t => b.doublePole * signed σ (poleColumn .double 0) (poleDual .double 0) t) +
  (fun t => b.simplePole * signed σ (poleColumn .simple 0) (poleDual .simple 0) t)

theorem Free.signed (b : Free) (σ : ℝ) : Signed σ (b.wave σ) :=
  ((((signed_background σ).scale _).add ((signed_origin σ).scale _)).add
    ((signed_pole σ .double 0).scale _)).add ((signed_pole σ .simple 0).scale _)

/-- The second argument equals one for the upper profile and the large-K
envelopes, and 1 − 20s/(21σ_K) for the lower profile. -/
def repulsiveFree (σ r : ℝ) : Free := ⟨r * (6/1000 * (1-σ)), r * (-44/100 * (1+σ)), 0, 0⟩

def scalarFree (a c d : ℝ) : Free := ⟨a,0,c,d⟩

end Vortex.Repulsive
end
