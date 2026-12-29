import ExactEnergy.Gaussian
import ExactEnergy.Mixture

/-!
# Lower bound and nonattainment at the collapse threshold

The Gaussian estimate applies at all widths above one. The zero Fourier
coefficient gives a strict improvement for sufficiently large widths, on
a set of positive mixture measure at every thickness, including zero.
-/

noncomputable section
open SQ SQ.Torus MeasureTheory Set TriangularVortexLattices.ExactEnergy
open scoped Real
namespace Vortex

variable {T : Torus}

private def mixTerm (u : State T) (a : ℝ) (k : Label) (t : ℝ) : ℝ :=
  (G 1 (sk T k) - G (1 + t / π) (sk T k)) * nuDensity a t * q u k

private lemma mixTerm_nonneg (u : State T) (a : ℝ) (k : Label) {t : ℝ} (ht : 0 < t) :
    0 ≤ mixTerm u a k t := by
  have hσ : 1 ≤ 1 + t / π := le_add_of_nonneg_right (by positivity)
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (G_anti (sk_nonneg T k) hσ))
    (by unfold nuDensity; positivity)) (q_bounds u k).1

private lemma mixTerm_eq (u : State T) (a : ℝ) (k : Label) (t : ℝ) :
    mixTerm u a k t =
      (1 - Real.exp (-t * ‖T.ak k‖ ^ 2)) * nuDensity a t *
        (G 1 (sk T k) * q u k) := by
  have he : G (1 + t / π) (sk T k) = Real.exp (-t * ‖T.ak k‖ ^ 2) * G 1 (sk T k) := by
    rw [G, G, ← Real.exp_add, sk]
    congr 1
    have hp := Real.pi_pos
    field_simp
    ring
  rw [mixTerm, he]
  ring

private lemma integrable_mixTerm (u : State T) {a : ℝ} (ha : 0 ≤ a) (k : Label) :
    IntegrableOn (mixTerm u a k) (Ioi 0) := by
  simp_rw [funext (mixTerm_eq u a k)]
  exact (integrableOn_diff ha (norm_nonneg (T.ak k))).mul_const _

private lemma integral_mixTerm (u : State T) {a : ℝ} (ha : 0 ≤ a) (k : Label) :
    ∫ t in Ioi (0 : ℝ), mixTerm u a k t =
      F a (Real.sqrt (sk T k)) * G 1 (sk T k) * q u k := by
  simp_rw [mixTerm_eq]
  rw [integral_mul_const, ← F_eq_integral_diff ha (norm_nonneg _), sk,
    Real.sqrt_sq (norm_nonneg _), mul_assoc]

private lemma tsum_mixTerm (u : State T) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (∑' k : Label, mixTerm u a k t) =
      (spectrum u (G 1) - spectrum u (G (1 + t / π))) * nuDensity a t := by
  unfold spectrum
  rw [← (summable_Gq u one_pos).tsum_sub (summable_Gq u (by positivity)), ← tsum_mul_right]
  apply tsum_congr
  intro k
  simp only [mixTerm]
  ring

/-- The spectral version of (diff), with the sum over the entire lattice. -/
theorem dipole_eq_integral_diff (u : State T) {a : ℝ} (ha : 0 ≤ a) :
    dipole a u = ∫ t in Ioi (0 : ℝ),
      (spectrum u (G 1) - spectrum u (G (1 + t / π))) * nuDensity a t := by
  have hs : Summable (fun k : Label => ∫ t in Ioi (0 : ℝ), ‖mixTerm u a k t‖) := by
    refine (summable_dipole u ha).congr fun k => ?_
    rw [← integral_mixTerm u ha k]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      (Real.norm_of_nonneg (mixTerm_nonneg u a k ht)).symm
  calc
    _ = ∑' k : Label, ∫ t in Ioi (0 : ℝ), mixTerm u a k t := by
      simp_rw [integral_mixTerm u ha]
      rfl
    _ = ∫ t in Ioi (0 : ℝ), ∑' k : Label, mixTerm u a k t :=
      (hasSum_integral_of_summable_integral_norm (integrable_mixTerm u ha) hs).tsum_eq
    _ = _ := setIntegral_congr_fun measurableSet_Ioi fun _ ht => tsum_mixTerm u a ht

theorem one_le_gaussian_spectrum (u : State T) {σ : ℝ} (hσ : 0 < σ) :
    1 ≤ spectrum u (G σ) := by
  have h := (summable_Gq u hσ).le_tsum 0
    (fun k _ => mul_nonneg (G_pos _ _).le (q_bounds u k).1)
  simpa [spectrum] using h

private def collapseGap (u : State T) (a t : ℝ) : ℝ :=
  collapseKernel a t * spectrum u (G 1) -
    (spectrum u (G 1) - spectrum u (G (1 + t / π))) * nuDensity a t

private lemma collapseGap_eq (u : State T) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    collapseGap u a t =
      (spectrum u (G (1 + t / π)) -
        2 / (1 + (1 + t / π)) * spectrum u (G 1)) * nuDensity a t := by
  have hp := Real.pi_pos
  have e : t / (2 * π + t) = 1 - 2 / (1 + (1 + t / π)) := by
    field_simp
    ring
  unfold collapseGap collapseKernel
  rw [e]
  ring

private lemma collapseGap_nonneg (u : State T) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ collapseGap u a t := by
  rw [collapseGap_eq u a ht]
  have hσ : 1 < 1 + t / π := lt_add_of_pos_right _ (by positivity)
  exact mul_nonneg (sub_nonneg.mpr (gaussian_spectrum_lower u hσ))
    (by unfold nuDensity; positivity)

/-- At sufficiently large width the zero Fourier mode alone beats the
two-particle bound. This makes the mixture strictly positive. -/
private lemma collapseGap_pos_tail (u : State T) (a : ℝ) {t : ℝ}
    (ht : 2 * spectrum u (G 1) * π < t) : 0 < collapseGap u a t := by
  have h0 : 0 < spectrum u (G 1) := lt_of_lt_of_le zero_lt_one (one_le_contact u)
  have ht' : 0 < t := lt_trans (by positivity) ht
  have hp : 2 * spectrum u (G 1) < t / π := (lt_div_iff₀ Real.pi_pos).mpr ht
  have he : 2 / (1 + (1 + t / π)) * spectrum u (G 1) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  rw [collapseGap_eq u a ht']
  exact mul_pos (sub_pos.mpr (he.trans_le (one_le_gaussian_spectrum u (by positivity))))
    (by unfold nuDensity; positivity)

/-- Strict dipolar estimate, including at zero thickness. -/
theorem dipole_lt_collapse (u : State T) {a : ℝ} (ha : 0 ≤ a) :
    dipole a u < collapseIntegral a * spectrum u (G 1) := by
  have hi : IntegrableOn (fun t =>
      (spectrum u (G 1) - spectrum u (G (1 + t / π))) * nuDensity a t) (Ioi 0) := by
    by_contra hn
    have h := dipole_pos u ha
    rw [dipole_eq_integral_diff u ha, integral_undef hn] at h
    exact lt_irrefl _ h
  have hj : IntegrableOn (collapseGap u a) (Ioi 0) :=
    ((collapseKernel_integrable a).mul_const _).sub hi
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] collapseGap u a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact collapseGap_nonneg u a ht
  have hpos : 0 < ∫ t in Ioi 0, collapseGap u a t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn hj).2
    have hsub : Ioi (2 * spectrum u (G 1) * π) ⊆ Function.support (collapseGap u a) ∩ Ioi 0 := by
      have hx : 0 < spectrum u (G 1) := lt_of_lt_of_le zero_lt_one (one_le_contact u)
      have hx' : 0 < 2 * spectrum u (G 1) * π := by positivity
      exact fun t ht => ⟨(collapseGap_pos_tail u a ht).ne', hx'.trans ht⟩
    apply lt_of_lt_of_le _ (measure_mono hsub)
    simp
  unfold collapseGap at hpos
  rw [integral_sub ((collapseKernel_integrable a).mul_const _) hi, integral_mul_const,
    ← dipole_eq_integral_diff u ha] at hpos
  exact sub_pos.mp hpos

/-- The bound in (bci), with strict inequality for positive coupling. -/
theorem energy_gt_collapse_lower (u : State T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (1 - b / collapseThreshold a) * spectrum u (G 1) < energy a b u := by
  rw [energy_affine u ha, collapseThreshold, div_inv_eq_mul, sub_mul, one_mul, mul_assoc]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (dipole_lt_collapse u ha) hb) _

theorem energy_collapse_lower (u : State T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - b / collapseThreshold a) * spectrum u (G 1) ≤ energy a b u := by
  rcases hb.eq_or_lt with h | h
  · rw [← h, energy_affine u ha]
    simp
  · exact (energy_gt_collapse_lower u ha h).le

/-- No normalized admissible state attains zero at the threshold. -/
theorem energy_pos_at_collapse (u : State T) {a : ℝ} (ha : 0 ≤ a) :
    0 < energy a (collapseThreshold a) u := by
  have h := energy_gt_collapse_lower u ha (collapseThreshold_pos a)
  rwa [div_self (collapseThreshold_pos a).ne', sub_self, zero_mul] at h

/-- Boundedness from below for every coupling at or below collapse. -/
theorem energy_pos_of_le_collapse (u : State T) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ collapseThreshold a) : 0 < energy a b u :=
  (energy_pos_at_collapse u ha).trans_le ((energy_strictAnti u ha).antitone hb)

/-- The energies of all normalized torus states, allowing every positive flux. -/
def allEnergies (a b : ℝ) : Set ℝ := {e | ∃ (T : Torus) (u : State T), energy a b u = e}

/-- The bounded direction of Theorem 1(iii). -/
theorem boundedBelow_of_le_collapse {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ collapseThreshold a) : BddBelow (allEnergies a b) := by
  refine ⟨0, ?_⟩
  rintro e ⟨T, u, rfl⟩
  exact (energy_pos_of_le_collapse u ha hb).le

theorem zero_not_mem_at_collapse {a : ℝ} (ha : 0 ≤ a) :
    0 ∉ allEnergies a (collapseThreshold a) := by
  rintro ⟨T, u, hu⟩
  exact (energy_pos_at_collapse u ha).ne' hu

/-- A strictly positive bound uniform over all states and all cells below collapse. -/
theorem uniform_energy_lower_of_lt_collapse {a b : ℝ} (ha : 0 ≤ a)
    (hb : b < collapseThreshold a) :
    ∃ c : ℝ, 0 < c ∧ ∀ e ∈ allEnergies a b, c ≤ e := by
  rcases le_total b 0 with h | h
  · refine ⟨1, one_pos, ?_⟩
    rintro e ⟨T, u, rfl⟩
    exact (one_le_contact u).trans (energy_nonpositive_coupling u ha h).2
  · have hc : 0 < 1 - b / collapseThreshold a :=
      sub_pos.mpr ((div_lt_one (collapseThreshold_pos a)).mpr hb)
    refine ⟨_, hc, ?_⟩
    rintro e ⟨T, u, rfl⟩
    exact (le_mul_of_one_le_right hc.le (one_le_contact u)).trans (energy_collapse_lower u ha h)

end Vortex
end
