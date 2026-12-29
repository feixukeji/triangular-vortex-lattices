import ExactEnergy.Multi
import ExactEnergy.Sharpness

/-!
# The attractive coupling and its critical endpoint

For positive Fourier weights the pairwise penalty vanishes exactly when
the physical densities coincide. At the critical coupling this gives a
zero minimum. Below it the diagonal tuples already diverge at contact.
-/

open SQ SQ.Torus Set Filter Topology
open scoped Real
noncomputable section
namespace Vortex

variable {T : Torus} {K : ℕ}

def criticalAlpha (K : ℕ) : ℝ := -1 / ((K : ℝ) - 1)

def Coincident (U : Fin K → State T) : Prop :=
  ∀ i j, density (U i) = density (U j)

lemma criticalAlpha_neg (hK : 1 < K) : criticalAlpha K < 0 := by
  exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast hK))

lemma cAlpha_critical (hK : 1 < K) : cAlpha K (criticalAlpha K) = 0 := by
  have h : (0 : ℝ) < K - 1 := sub_pos.mpr (by exact_mod_cast hK)
  rw [cAlpha, criticalAlpha, mul_div_cancel₀ _ h.ne']
  ring

lemma cAlpha_strictMono (hK : 1 < K) : StrictMono (cAlpha K) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h
    (sub_pos.mpr (by exact_mod_cast hK : (1 : ℝ) < K))) _

lemma w_pos_of_le {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ √π * a) (x : ℝ) :
    0 < w a b x := by
  apply mul_pos _ (G_pos _ _)
  apply sub_pos.mpr
  refine (mul_le_mul_of_nonneg_right hb (F_nonneg (Real.sqrt_nonneg _))).trans_lt ?_
  rcases ha.eq_or_lt with h|h
  · simp [← h]
  · rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < √π * a)).mp (F_lt_inv h (Real.sqrt_nonneg _))

/-- Uniqueness in the pointwise Fourier expansion of the density. -/
theorem density_eq_iff_A (u v : State T) :
    density u = density v ↔ ∀ k, A u.u k = A v.u k := by
  constructor
  · intro h k
    have he : rhoHat u k = rhoHat v k := by rw [rhoHat, rhoHat, h]
    rw [density_fourier, density_fourier] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') he
  · intro h
    funext z
    obtain ⟨s,t,rfl⟩ := T.coords z
    apply Complex.ofReal_injective
    refine (Gd_fourier u.u s t).unique ((Gd_fourier v.u s t).congr_fun ?_)
    intro n
    rw [coef2_Gd, coef2_Gd, h]

lemma pairEnergy_nonneg (u v : State T) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ √π * a) :
    0 ≤ pairEnergy a b u v :=
  tsum_nonneg fun _ => mul_nonneg (w_pos_of_le ha hb _).le (sq_nonneg _)

lemma pairEnergy_eq_zero_iff (u v : State T) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ √π * a) :
    pairEnergy a b u v = 0 ↔ density u = density v := by
  rw [density_eq_iff_A]
  constructor
  · intro h k
    by_contra hn
    have he : 0 < pairEnergy a b u v := (summable_pairEnergy u v ha b).tsum_pos (i := k)
      (fun _ => mul_nonneg (w_pos_of_le ha hb _).le (sq_nonneg _))
      (mul_pos (w_pos_of_le ha hb _) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2))
    exact he.ne' h
  · intro h
    simp [pairEnergy, pairPower, h]

lemma total_pair_nonneg (U : Fin K → State T) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ √π * a) :
    0 ≤ ∑ i, ∑ j, pairEnergy a b (U i) (U j) :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => pairEnergy_nonneg _ _ ha hb))

lemma total_pair_eq_zero_iff (U : Fin K → State T) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ √π * a) :
    (∑ i, ∑ j, pairEnergy a b (U i) (U j)) = 0 ↔ Coincident U := by
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => pairEnergy_nonneg _ _ ha hb))]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => pairEnergy_nonneg _ _ ha hb),
    pairEnergy_eq_zero_iff _ _ ha hb, Coincident]

lemma multiEnergy_critical (U : Fin K → State T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (hK : 1 < K) :
    multiEnergy a b (criticalAlpha K) U =
      (-criticalAlpha K / 2) * (∑ i, ∑ j, pairEnergy a b (U i) (U j)) := by
  rw [multiEnergy_pair _ ha, cAlpha_critical hK]
  ring

theorem critical_minimum (hK : 1 < K) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ √π * a) :
    IsLeast (allMultiEnergies K a b (criticalAlpha K)) 0 ∧
    ∀ (S : Torus) (U : Fin K → State S),
      multiEnergy a b (criticalAlpha K) U = 0 ↔ Coincident U := by
  have hc : 0 < -criticalAlpha K / 2 := half_pos (neg_pos.mpr (criticalAlpha_neg hK))
  constructor
  · constructor
    · obtain ⟨u⟩ := state_nonempty triTorus
      exact ⟨_, fun _ => u, by rw [multiEnergy_const K u ha, cAlpha_critical hK]; ring⟩
    · rintro _ ⟨S,U,rfl⟩
      rw [multiEnergy_critical _ ha _ hK]
      exact mul_nonneg hc.le (total_pair_nonneg U ha hb)
  · intro S U
    rw [multiEnergy_critical _ ha _ hK, mul_eq_zero, or_iff_right hc.ne',
      total_pair_eq_zero_iff _ ha hb]

/-- Transfer of any scalar sharp lower bound to the attractive problem
in the full region with positive weights, including the equality conditions. -/
theorem attractive_of_scalar (U : Fin K → State T) (hK : 1 < K)
    {a b α m : ℝ} (ha : 0 ≤ a) (hb : b ≤ √π * a)
    (hlo : criticalAlpha K < α) (hhi : α < 0) (hm : ∀ i, m ≤ energy a b (U i)) :
    (K : ℝ) * cAlpha K α * m ≤ multiEnergy a b α U ∧
    (multiEnergy a b α U = (K : ℝ) * cAlpha K α * m ↔
      (∀ i, energy a b (U i) = m) ∧ Coincident U) := by
  have hc : 0 < cAlpha K α := (cAlpha_critical hK).symm.trans_lt (cAlpha_strictMono hK hlo)
  have hn : 0 < -α / 2 := half_pos (neg_pos.mpr hhi)
  have h₁ : 0 ≤ ∑ i, (energy a b (U i) - m) :=
    Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hm i))
  have h₂ := total_pair_nonneg U ha hb
  have he : multiEnergy a b α U - (K : ℝ) * cAlpha K α * m =
      cAlpha K α * (∑ i, (energy a b (U i) - m)) +
      (-α / 2) * (∑ i, ∑ j, pairEnergy a b (U i) (U j)) := by
    rw [multiEnergy_pair _ ha]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h₃ := mul_nonneg hc.le h₁
  have h₄ := mul_nonneg hn.le h₂
  rw [← sub_nonneg, ← sub_eq_zero, he]
  refine ⟨add_nonneg h₃ h₄, ?_⟩
  rw [add_eq_zero_iff_of_nonneg h₃ h₄, mul_eq_zero, or_iff_right hc.ne',
      mul_eq_zero, or_iff_right hn.ne', total_pair_eq_zero_iff _ ha hb,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hm i))]
  simp [sub_eq_zero]

/-- At contact the coherent sequence diverges with positive sign. -/
theorem trialSequence_contact {S : Torus} (hS : S.N = 1) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => energy a 0 (trialSequence hS n).2) atTop atTop := by
  have h := trialSequence_asymptotic hS ha 0
  simp only [zero_div, sub_zero, mul_one] at h
  simpa only [sub_add_cancel] using h.add_atTop (scale_tendsto (by norm_num : (0 : ℝ) < 2))

theorem not_boundedBelow_contact_of_lt_critical (hK : 1 < K)
    {a α : ℝ} (ha : 0 ≤ a) (hα : α < criticalAlpha K) :
    ¬ BddBelow (allMultiEnergies K a 0 α) := by
  have hc : cAlpha K α < 0 := (cAlpha_strictMono hK hα).trans_eq (cAlpha_critical hK)
  have hn := (trialSequence_contact triTorus_N ha).const_mul_atTop_of_neg
    (mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < K) hc)
  rw [not_bddBelow_iff]
  intro c
  obtain ⟨n,hn⟩ := (hn.eventually (eventually_lt_atBot c)).exists
  let u := (trialSequence triTorus_N n).2
  exact ⟨_, ⟨_, fun _ => u, multiEnergy_const K u ha _ _⟩, hn⟩

end Vortex
end
