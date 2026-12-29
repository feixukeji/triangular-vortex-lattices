import Vortex.Spectrum

/-!
# Multicomponent Fourier energy

The component phases may be unrelated. All series run over the full
reciprocal lattice. This file proves absolute convergence, splitting at
the repulsive endpoints and the pairwise difference formula (negative).
-/

open SQ SQ.Torus Set
open scoped Real InnerProductSpace
noncomputable section
namespace Vortex

variable {T : Torus} {K : ℕ}

def totalAmp (U : Fin K → State T) (k : Label) : ℂ := ∑ i, A (U i).u k

def multiPower (α : ℝ) (U : Fin K → State T) (k : Label) : ℝ :=
  (1 - α) * (∑ i, q (U i) k) + α * ‖totalAmp U k‖ ^ 2

def multiEnergy (a b α : ℝ) (U : Fin K → State T) : ℝ :=
  ∑' k : Label, w a b (sk T k) * multiPower α U k

def allMultiEnergies (K : ℕ) (a b α : ℝ) : Set ℝ :=
  {e | ∃ (T : Torus) (U : Fin K → State T), multiEnergy a b α U = e}

def cAlpha (K : ℕ) (α : ℝ) := 1 + ((K : ℝ) - 1) * α

def pairPower (u v : State T) (k : Label) := ‖A u.u k - A v.u k‖ ^ 2

def pairEnergy (a b : ℝ) (u v : State T) :=
  ∑' k : Label, w a b (sk T k) * pairPower u v k

lemma pairPower_symm (u v : State T) (k : Label) : pairPower u v k = pairPower v u k := by
  rw [pairPower, pairPower, norm_sub_rev]

lemma pairEnergy_symm (a b : ℝ) (u v : State T) : pairEnergy a b u v = pairEnergy a b v u := by
  simp only [pairEnergy, pairPower_symm u v]

@[simp] lemma pairEnergy_self (a b : ℝ) (u : State T) : pairEnergy a b u u = 0 := by
  simp [pairEnergy, pairPower]

@[simp] lemma totalAmp_zero (U : Fin K → State T) : totalAmp U 0 = K := by
  simp [totalAmp, A_zero, State.mass_one]

lemma norm_totalAmp_le (U : Fin K → State T) (k : Label) : ‖totalAmp U k‖ ≤ K := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun i => ‖A (U i).u k‖)
    (g := fun _ => (1 : ℝ)) (fun i _ => (norm_A_le _ k).trans_eq (U i).mass_one)

lemma pairPower_le (u v : State T) (k : Label) : pairPower u v k ≤ 4 := by
  have h := (norm_sub_le (A u.u k) (A v.u k)).trans
    (add_le_add ((norm_A_le _ k).trans_eq u.mass_one) ((norm_A_le _ k).trans_eq v.mass_one))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)

lemma summable_pairEnergy (u v : State T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Summable (fun k : Label => w a b (sk T k) * pairPower u v k) := by
  apply Summable.of_norm_bounded ((summable_w T ha b).norm.mul_right 4)
  intro k
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ pairPower u v k from sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pairPower_le u v k) (norm_nonneg _)

lemma summable_totalEnergy (U : Fin K → State T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Summable (fun k : Label => w a b (sk T k) * ‖totalAmp U k‖^2) := by
  apply Summable.of_norm_bounded ((summable_w T ha b).norm.mul_right ((K:ℝ)^2))
  intro k
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_totalAmp_le U k) 2)
    (norm_nonneg _)

lemma hasSum_individual (U : Fin K → State T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    HasSum (fun k : Label => w a b (sk T k) * ∑ i, q (U i) k) (∑ i, energy a b (U i)) := by
  simp only [energy_eq, spectrum, Finset.mul_sum]
  exact hasSum_sum (fun i _ => (summable_mul_q (U i) (summable_w T ha b)).hasSum)

theorem hasSum_multiEnergy (U : Fin K → State T) {a : ℝ} (ha : 0 ≤ a) (b α : ℝ) :
    HasSum (fun k : Label => w a b (sk T k) * multiPower α U k)
      ((1 - α) * (∑ i, energy a b (U i)) + α * multiEnergy a b 1 U) := by
  have ht : multiEnergy a b 1 U = ∑' k : Label, w a b (sk T k) * ‖totalAmp U k‖ ^ 2 := by
    simp [multiEnergy, multiPower]
  rw [ht]
  refine (((hasSum_individual U ha b).mul_left (1 - α)).add
    ((summable_totalEnergy U ha b).hasSum.mul_left α)).congr_fun fun k => ?_
  unfold multiPower
  ring

theorem summable_multiEnergy (U : Fin K → State T) {a : ℝ} (ha : 0 ≤ a) (b α : ℝ) :
    Summable (fun k : Label => w a b (sk T k) * multiPower α U k) :=
  (hasSum_multiEnergy U ha b α).summable

theorem multiEnergy_affine (U : Fin K → State T) {a : ℝ} (ha : 0 ≤ a) (b α : ℝ) :
    multiEnergy a b α U =
    (1 - α) * (∑ i, energy a b (U i)) + α * multiEnergy a b 1 U :=
  (hasSum_multiEnergy U ha b α).tsum_eq

theorem multiEnergy_zero (U : Fin K → State T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    multiEnergy a b 0 U = ∑ i, energy a b (U i) := by
  simpa using multiEnergy_affine U ha b 0

lemma sum_pairPower (U : Fin K → State T) (k : Label) :
    (∑ i, ∑ j, pairPower (U i) (U j) k) =
      2 * ((K : ℝ) * (∑ i, q (U i) k) - ‖totalAmp U k‖^2) := by
  unfold pairPower q totalAmp
  rw [← real_inner_self_eq_norm_sq (∑ i, A (U i).u k), sum_inner]
  simp only [inner_sum, norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The frequency-by-frequency identity, with each unordered pair counted twice. -/
theorem multiPower_pair (α : ℝ) (U : Fin K → State T) (k : Label) :
    multiPower α U k = cAlpha K α * (∑ i, q (U i) k) -
      α / 2 * (∑ i, ∑ j, pairPower (U i) (U j) k) := by
  rw [sum_pairPower, multiPower, cAlpha]
  ring

theorem multiEnergy_pair (U : Fin K → State T) {a : ℝ} (ha : 0 ≤ a) (b α : ℝ) :
    multiEnergy a b α U = cAlpha K α * (∑ i, energy a b (U i)) -
      α / 2 * (∑ i, ∑ j, pairEnergy a b (U i) (U j)) := by
  have hp : HasSum (fun k : Label => ∑ i, ∑ j,
      w a b (sk T k) * pairPower (U i) (U j) k) (∑ i, ∑ j, pairEnergy a b (U i) (U j)) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => (summable_pairEnergy (U i) (U j) ha b).hasSum))
  apply HasSum.tsum_eq
  refine (((hasSum_individual U ha b).mul_left (cAlpha K α)).sub
    (hp.mul_left (α / 2))).congr_fun fun k => ?_
  rw [multiPower_pair]
  simp only [← Finset.mul_sum]
  ring

theorem multiEnergy_negative (U : Fin K → State T) {a α : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (hα : α ≤ 0) :
    multiEnergy a b α U = cAlpha K α * (∑ i, energy a b (U i)) +
      |α| * (∑ i, ∑ j with i < j, pairEnergy a b (U i) (U j)) := by
  have he (i j : Fin K) : pairEnergy a b (U i) (U j) =
      (if i < j then pairEnergy a b (U i) (U j) else 0) +
      (if j < i then pairEnergy a b (U j) (U i) else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt, pairEnergy_symm a b (U j) (U i)]
  rw [multiEnergy_pair U ha, abs_of_nonpos hα]
  conv_lhs => enter [2, 2, 2, i, 2, j]; rw [he i j]
  simp only [Finset.sum_add_distrib, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun i j => if j < i then pairEnergy a b (U j) (U i) else 0)]
  ring

lemma multiEnergy_const (K : ℕ) (u : State T) {a : ℝ} (ha : 0 ≤ a) (b α : ℝ) :
    multiEnergy a b α (fun _ : Fin K => u) = (K : ℝ) * cAlpha K α * energy a b u := by
  rw [multiEnergy_pair _ ha]
  simp
  ring

end Vortex
end
