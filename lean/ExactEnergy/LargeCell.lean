import ExactEnergy.CoherentError
import ExactEnergy.Lower
import ExactFourier.Basis
import Vortex.Scaling

/-!
# Large cells and the ideal comparison energy

A one-flux basis is enlarged by a positive integer. The new reciprocal
lattice is contracted by the same factor. This realizes the scalar lattice
sums in the coherent-state estimate by admissible fields.
-/

open SQ SQ.Torus MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace

noncomputable section
namespace Vortex

variable {S : Torus}

private lemma scaled_area (hS : S.N = 1) (n : ℕ) :
    crs ((n : ℂ) * S.ω 0) ((n : ℂ) * S.ω 1) = ((n ^ 2 : ℕ) : ℝ) := by
  have he : crs (S.ω 0) (S.ω 1) = 1 := by rw [S.area, hS, Nat.cast_one]
  have h : crs ((n : ℂ) * S.ω 0) ((n : ℂ) * S.ω 1) =
      (n : ℝ) ^ 2 * crs (S.ω 0) (S.ω 1) := by
    simp [crs, Complex.mul_im, Complex.mul_re]
    ring
  rw [h, he, mul_one, Nat.cast_pow]

def largeCell (hS : S.N = 1) (n : ℕ) (hn : 0 < n) : Torus where
  ω := basisOfLinearIndependentOfCardEqFinrank
    (independent_of_area (show crs ((n : ℂ) * S.ω 0) ((n : ℂ) * S.ω 1) ≠ 0 by
      rw [scaled_area hS]
      positivity)) (Module.finrank_eq_card_basis Complex.basisOneI).symm
  N := n ^ 2
  N_pos := pow_pos hn _
  area := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact scaled_area hS n

lemma largeCell_lat (hS : S.N = 1) {n : ℕ} (hn : 0 < n) (k : Label) :
    (largeCell hS n hn).lat k = (n : ℂ) * S.lat k := by
  simp [lat, clat, largeCell, coe_basisOfLinearIndependentOfCardEqFinrank]
  ring

lemma largeCell_norm_lat (hS : S.N = 1) {n : ℕ} (hn : 0 < n) (k : Label) :
    ‖(largeCell hS n hn).lat k‖ ^ 2 = (n : ℝ) ^ 2 * sk S k := by
  rw [largeCell_lat, norm_mul, Complex.norm_natCast, mul_pow, sk, ak, hS, Nat.cast_one, div_one]

lemma largeCell_sk (hS : S.N = 1) {n : ℕ} (hn : 0 < n) (k : Label) :
    sk (largeCell hS n hn) k = sk S k / (n : ℝ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hN : (largeCell hS n hn).N = n ^ 2 := rfl
  rw [sk, ak, norm_div, div_pow, largeCell_norm_lat hS hn k, Complex.norm_natCast, hN,
    Nat.cast_pow]
  field_simp

lemma largeCell_theta (hS : S.N = 1) {n : ℕ} (hn : 0 < n) (P : ℝ → ℝ) :
    theta (largeCell hS n hn) P = scaledTheta S n P := by
  unfold theta scaledTheta
  simp_rw [largeCell_sk hS hn]

lemma largeCell_coherentTail (hS : S.N = 1) {n : ℕ} (hn : 0 < n) :
    coherentTail (largeCell hS n hn) =
      ∑' k : Label, if k = 0 then 0 else G (1/4) ((n : ℝ) ^ 2 * sk S k) := by
  unfold coherentTail
  simp_rw [largeCell_norm_lat hS hn]


def trialTail (S : Torus) (n : ℕ) : ℝ :=
  ∑' k : Label, if k = 0 then 0 else G (1/4) ((n : ℝ) ^ 2 * sk S k)

lemma trialTail_tendsto (S : Torus) : Tendsto (trialTail S) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * trialTail S n) atTop (𝓝 0) :=
    scaled_tail_zero S
  have hn (n : ℕ) : 0 ≤ trialTail S n := by
    apply tsum_nonneg
    intro k
    split
    · exact le_rfl
    · exact (G_pos _ _).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall hn) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn'
  exact le_mul_of_one_le_left (hn n) (one_le_pow₀ (by exact_mod_cast hn'))

lemma trialTail_theta_tendsto (hS : S.N = 1) :
    Tendsto (fun n : ℕ => trialTail S n * scaledTheta S n (G (1/4))) atTop (𝓝 0) := by
  have h := (trialTail_tendsto S).mul (scaledG_residual S hS (by norm_num : (0:ℝ) < 1/4))
  have h' : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * trialTail S n) atTop (𝓝 0) :=
    scaled_tail_zero S
  have he := h.add (h'.const_mul 4)
  rw [mul_zero, mul_zero, add_zero] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  ring

/-- A single sequence of normalized states works for all thicknesses and
couplings. The finitely many small cells where the bound does not yet
ensure a nonzero evaluation vector can use any unit state. -/
def trialSequence (hS : S.N = 1) (n : ℕ) : Σ T : Torus, State T :=
  if hn : 0 < n ∧ trialTail S n < 1/2 then
    let T := largeCell hS n hn.1
    let p := (state_nonempty T).some.phase
    ⟨T, coherentState p (by rw [largeCell_coherentTail]; exact hn.2)⟩
  else ⟨S, (state_nonempty S).some⟩

lemma trialSequence_good (S : Torus) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ trialTail S n < 1/2 :=
  (eventually_gt_atTop 0).and ((trialTail_tendsto S).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))

lemma trialSequence_flux (hS : S.N = 1) :
    ∀ᶠ n : ℕ in atTop, (trialSequence hS n).1.N = n ^ 2 := by
  filter_upwards [trialSequence_good S] with n hn
  rw [trialSequence, dite_eq_left hn]
  rfl

/-- The error tends to zero in absolute energy, even at the critical coupling. -/
theorem trialSequence_error (hS : S.N = 1) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Tendsto (fun n : ℕ => energy a b (trialSequence hS n).2 -
      (scaledTheta S n (G 2) - b * scaledTheta S n (fun x => F a (Real.sqrt x) * G 2 x)))
      atTop (𝓝 0) := by
  have hlim := (trialTail_theta_tendsto hS).const_mul (trialConstant b)
  rw [mul_zero] at hlim
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [trialSequence_good S] with n hn
  let T := largeCell hS n hn.1
  let p := (state_nonempty T).some.phase
  have h : coherentTail T < 1/2 := by rw [largeCell_coherentTail]; exact hn.2
  have he := coherentState_energy_error p h ha b
  rw [trialEnergy, largeCell_theta, largeCell_theta, largeCell_coherentTail, largeCell_theta] at he
  dsimp only [Function.comp_apply]
  rw [trialSequence, dite_eq_left hn]
  exact he

end Vortex
end
