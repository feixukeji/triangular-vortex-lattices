import ExactIntegration.QuadratureWaves

/-!
# The complete integrals of the band columns

The kth positive frequency ends at 2k/36. Integrating each summand
through its last active panel makes the cutoff at the endpoint exact.
-/

noncomputable section
namespace TriangularVortexLattices.ExactCertificates.Quadrature
open MeasureTheory Metric Spectrum
open scoped Real

open Pole Set

def edge (i : ℕ) : ℝ := i / 36
def midpoint (i : ℕ) : ℝ := edge i + 1/72

def waveSum (dual : Bool) (j : Order) (a : ℂ) (m : ℕ) (n t : ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range (2*m), sample (midpoint i) (jetWave dual j a (m/18) n t k)

def bandSum (dual : Bool) (j : Order) (n : ℤ) (t : ℝ) (k : ℕ) :=
  ∑ m : Fin 16, waveSum dual j (periodicExpansion.a m) m.val n t k

def bandWaves (dual : Bool) (j : Order) (n : ℤ) :=
  if dual then (poleBand j n).spectrum.dual.normalized else (poleBand j n).spectrum.normalized

theorem jetWave_continuous (dual : Bool) (j : Order) (a : ℂ) (u n t : ℝ) (k : ℕ) :
    Continuous fun y : ℝ => jetWave dual j a u n t k y := by
  rw [continuous_iff_continuousAt]
  intro y
  exact (jetWave_diff dual j a u n t k
    (mem_closedBall_self (x := (y:ℂ)) (by norm_num : (0:ℝ) ≤ 1/36))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt

theorem jetWave_integrable (dual : Bool) (j : Order) (a : ℂ) (u n t : ℝ) (k : ℕ) :
    Integrable ((Ioc 0 u).indicator (fun y : ℝ => jetWave dual j a u n t k y)) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  exact (jetWave_continuous _ _ _ _ _ _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem coefficient_eq (j : Order) (a : ℂ) (u n y : ℝ) :
    coefficient j a u n y = a * phase (u-y) n * amplitude j u y := by
  simp [coefficient, phase, poleAmplitude_real]

theorem band_term (dual : Bool) (j : Order) (n : ℤ) (t : ℝ) (k : ℕ) (y : ℝ) :
    (bandWaves dual j n).term k t y =
      ∑ m : Fin 16, (Ioc (0:ℝ) (periodicExpansion.u m)).indicator
        (fun z : ℝ => jetWave dual j (periodicExpansion.a m) (periodicExpansion.u m) n t k z) y := by
  have he : (bandWaves dual j n).term k t y =
      rate (waveWidth dual (freq y))^k *
        (waveAmplitude dual (freq y) *
          ∑ m : Fin 16, density j (periodicExpansion.a m) (periodicExpansion.u m) n y) *
          Complex.exp (rate (waveWidth dual (freq y)) * t) := by
    cases dual
    · rw [show waveAmplitude false (freq y) = 1 from rfl, one_mul]
      rfl
    · rfl
  rw [he, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hy : y ∈ Ioc (0:ℝ) (periodicExpansion.u m)
  · have hf : freq y = y := by
      rw [freq, min_eq_left (hy.2.trans (periodicExpansion.upper m)), max_eq_right hy.1.le]
    rw [hf, density, Set.indicator_of_mem hy, Set.indicator_of_mem hy, jetWave, coefficient_eq]
  · simp [density, hy]

theorem band_integral (dual : Bool) (j : Order) (n : ℤ) (t : ℝ) (k : ℕ) :
    (bandWaves dual j n).moment k t =
      ∑ m : Fin 16, ∫ y in (0:ℝ)..periodicExpansion.u m,
        jetWave dual j (periodicExpansion.a m) (periodicExpansion.u m) n t k y := by
  rw [Waves.moment]
  simp_rw [band_term]
  rw [integral_finsetSum _ (fun m _ => jetWave_integrable _ _ _ _ _ _ _)]
  exact Finset.sum_congr rfl fun m _ => by
    rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le
      (periodicExpansion.nonneg m)]

theorem waveSum_error (dual : Bool) (j : Order) (a : ℂ) (m : Fin 16) (k : ℕ)
    {n t : ℝ} (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85) :
    ‖(∫ y in (0:ℝ)..periodicExpansion.u m,
        jetWave dual j a (periodicExpansion.u m) n t k y) -
      waveSum dual j a m.val n t k‖ ≤
      (2*m.val:ℝ) * (‖a‖ * diskBound dual k / 10^34) := by
  let f := jetWave dual j a (periodicExpansion.u m) n t k
  have he : edge (2*m.val) = periodicExpansion.u m := by
    change edge _ = m.val / 18
    unfold edge
    push_cast
    ring
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun y : ℝ => f y) (a := edge) (n := 2*m.val)
    (μ := volume) (fun _ _ => (jetWave_continuous _ _ _ _ _ _ _).intervalIntegrable _ _)
  rw [he, show edge 0 = 0 by norm_num [edge]] at h
  rw [← h, waveSum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ‖a‖ * diskBound dual k / 10^34) ?_).trans ?_
  · intro i hi
    have hc : 0 ≤ midpoint i := by unfold midpoint edge; positivity
    have hi' : (i:ℝ) + 1 ≤ 2*m.val := by
      exact_mod_cast (show i + 1 ≤ 2*m.val from Finset.mem_range.mp hi)
    have hcu : midpoint i ≤ periodicExpansion.u m := by
      rw [← he]
      unfold midpoint edge
      push_cast
      linarith
    have hp := jetWave_panel dual j a k hc hcu (periodicExpansion.upper m) hn hn' ht ht'
    rw [show midpoint i - 1/72 = edge i by unfold midpoint; ring,
      show midpoint i + 1/72 = edge (i+1) by unfold midpoint edge; push_cast; ring] at hp
    exact hp
  · simp

/-- Every positive frequency contributes twice its index in panels. -/
theorem panel_mass : (∑ m : Fin 16, (2*m.val:ℝ) * ‖periodicExpansion.a m‖) ≤ 1440 := by
  have h := weighted_bounds.1
  unfold weightedSum at h
  calc
    _ ≤ 12 * ∑ m, ‖periodicExpansion.a m‖ * (π * periodicExpansion.u m)^1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      change 2*(m.val:ℝ) * ‖periodicExpansion.a m‖ ≤
        12 * (‖periodicExpansion.a m‖ * (π * ((m.val:ℝ)/18))^1)
      have hp := mul_le_mul_of_nonneg_right (show 3 ≤ π by linarith [Real.pi_gt_d2])
        (show 0 ≤ (m.val:ℝ) * ‖periodicExpansion.a m‖ by positivity)
      linarith only [hp]
    _ ≤ 1440 := by linarith

def bandError (dual : Bool) (k : ℕ) := 1440 * diskBound dual k / 10^34

theorem bandSum_error (dual : Bool) (j : Order) (k : ℕ) {n : ℤ} {t : ℝ}
    (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85) :
    ‖(bandWaves dual j n).moment k t - bandSum dual j n t k‖ ≤ bandError dual k := by
  rw [band_integral, bandSum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (fun m _ => waveSum_error dual j (periodicExpansion.a m) m k
      (by exact_mod_cast hn) (by exact_mod_cast hn') ht ht')).trans ?_)
  have hb := diskBound_nonneg dual k
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right panel_mass hb)
    (by positivity : (0:ℝ) ≤ 10^34))
  rw [Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_le_sum fun m _ => by ring_nf; exact le_rfl

theorem band_derivative_error (dual : Bool) (j : Order) (k : ℕ) {n : ℤ} {t : ℝ}
    (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85) :
    |iteratedDeriv k (if dual then poleDual j n else poleColumn j n) t -
      (bandSum dual j n t k).re| ≤ bandError dual k := by
  have he : (if dual then poleDual j n else poleColumn j n) = (bandWaves dual j n).profile := by
    cases dual <;> rfl
  rw [he, Waves.iterated, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (bandSum_error dual j k hn hn' ht ht')

theorem combined_error (j : Order) (k : ℕ) {n : ℤ} {t σ : ℝ}
    (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85) (hσ : |σ| ≤ 1) :
    |(iteratedDeriv k (poleColumn j n) t + σ * iteratedDeriv k (poleDual j n) t) -
      ((bandSum false j n t k).re + σ * (bandSum true j n t k).re)| ≤
      bandError false k + bandError true k := by
  rw [add_sub_add_comm, ← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add (band_derivative_error false j k hn hn' ht ht') ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans
    (band_derivative_error true j k hn hn' ht ht')


end TriangularVortexLattices.ExactCertificates.Quadrature

