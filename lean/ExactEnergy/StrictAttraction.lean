import ExactEnergy.AttractivePenalty
import Vortex.IntegrateGap

/-!
# Transfer from the scalar node estimates to strict attraction

Only the two scalar inequalities at contact and b₁ are used in the
nonnegative b range. For the whole half-line, the final theorem takes
the two rational-profile estimates and integrates them. All correction
terms, convergence claims and equality implications are proved here or
in the imported modules.
-/

open SQ SQ.Torus Set
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates
open scoped Real
noncomputable section
namespace Vortex.Attractive

variable {K : ℕ} {T : Torus} {a b α : ℝ}

/-- Split between contact and the guaranteed one-component endpoint. -/
lemma scalar_affine (u : State T) (ha : 0 ≤ a) (b : ℝ) :
    energy a b u - theta triTorus (w a b) =
      (1-b / b₁ a) * deficit u (G 1) + (b / b₁ a) * deficit u (w a (b₁ a)) := by
  obtain ⟨v⟩ := state_nonempty triTorus
  rw [← energy_one_flux a b v triTorus_N,tri_deficit u v,tri_deficit u v,
    ← energy_eq, ← energy_eq]
  simp only [energy_affine _ ha]
  have hb := b₁_pos ha
  field_simp
  ring

lemma scalar_nonneg_b (u : State T) (ha : 0 ≤ a) (hk : 0 < kappa K α)
    (hb₀ : 0 ≤ b) (hb : b ≤ threshold a K α)
    (hcontact : epsilon₀ * nodeGap u ≤ deficit u (G 1))
    (hend : 0 ≤ deficit u (w a (b₁ a))) :
    (delta a (cutoff K α) / 2 * epsilon₀) * nodeGap u ≤
      energy a b u - theta triTorus (w a b) := by
  have he : 0 < epsilon₀ := by norm_num [epsilon₀]
  have hn := mul_nonneg he.le (nodeGap_nonneg u)
  rw [scalar_affine u ha, mul_assoc _ epsilon₀]
  refine le_add_of_le_of_nonneg (mul_le_mul (buffer ha hk hb) hcontact hn
    ((half_pos (delta_pos ha (cutoff_pos hk))).le.trans (buffer ha hk hb))) ?_
  exact mul_nonneg (div_nonneg hb₀ (b₁_pos ha).le) hend

/-- The correction leaves a positive scalar remainder and the complete
nonnegative corrected pair penalty. -/
theorem quantitative (X : Fin K → State T) (ha : 0 ≤ a)
    (hK : 1 < K) (hlo : criticalAlpha K < α) (hhi : α < 0) (b : ℝ)
    (hs : ∀ i, (delta a (cutoff K α) / 2 * epsilon₀) * nodeGap (X i) ≤
      energy a b (X i) - theta triTorus (w a b)) :
    cAlpha K α * (delta a (cutoff K α) / 4 * epsilon₀) * (∑ i, nodeGap (X i)) +
      |α| / 2 * totalPenalty a b α X ≤ multiEnergy a b α X -
        K * cAlpha K α * theta triTorus (w a b) := by
  have hk := kappa_pos hK hlo hhi
  have hc : 0 < cAlpha K α := (cAlpha_critical hK).symm.trans_lt (cAlpha_strictMono hK hlo)
  have hn : 0 ≤ ∑ i, nodeGap (X i) := Finset.sum_nonneg (fun _ _ => nodeGap_nonneg _)
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hi
  have h₁ := mul_le_mul_of_nonneg_left hi hc.le
  have h₂ := mul_le_mul_of_nonneg_left (totalPenalty_cost X ha hk b)
    (show 0 ≤ |α| / 2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (correction_budget ha hK hlo hhi) hn
  rw [multiEnergy_pair X ha]
  rw [abs_of_neg hhi] at h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

lemma equality_of_coincident (X : Fin K → State T) (ha : 0 ≤ a) (b α : ℝ)
    (ht : ∀ i, Triangular (X i)) (hc : Coincident X) :
    multiEnergy a b α X = K * cAlpha K α * theta triTorus (w a b) := by
  have he (i j : Fin K) : pairEnergy a b (X i) (X j) = 0 := by
    simp [pairEnergy, pairPower, (density_eq_iff_A _ _).mp (hc i j)]
  have hu (i : Fin K) : energy a b (X i) = theta triTorus (w a b) :=
    triangular_energy a b (X i) (ht i)
  rw [multiEnergy_pair X ha]
  simp [he,hu]
  ring

theorem of_scalar_margin (X : Fin K → State T) (ha : 0 ≤ a)
    (hK : 1 < K) (hlo : criticalAlpha K < α) (hhi : α < 0)
    (hb : b ≤ threshold a K α)
    (hs : ∀ i, (delta a (cutoff K α) / 2 * epsilon₀) * nodeGap (X i) ≤
      energy a b (X i) - theta triTorus (w a b)) :
    K * cAlpha K α * theta triTorus (w a b) ≤ multiEnergy a b α X ∧
      (multiEnergy a b α X = K * cAlpha K α * theta triTorus (w a b) ↔
        (∀ i, Triangular (X i)) ∧ Coincident X) := by
  have hk := kappa_pos hK hlo hhi
  have hc : 0 < cAlpha K α := (cAlpha_critical hK).symm.trans_lt (cAlpha_strictMono hK hlo)
  have hd := delta_pos ha (cutoff_pos hk)
  have he : 0 < epsilon₀ := by norm_num [epsilon₀]
  have hc₁ : 0 < cAlpha K α * (delta a (cutoff K α) / 4 * epsilon₀) := by positivity
  have hc₂ : 0 < |α| / 2 := half_pos (abs_pos.mpr hhi.ne)
  have hm₁ := mul_nonneg hc₁.le (Finset.sum_nonneg (s := Finset.univ)
    (f := fun i => nodeGap (X i)) (fun i _ => nodeGap_nonneg _))
  have hm₂ := mul_nonneg hc₂.le (totalPenalty_nonneg X ha hk hb)
  have hu := quantitative X ha hK hlo hhi b hs
  refine ⟨sub_nonneg.mp ((add_nonneg hm₁ hm₂).trans hu), ?_⟩
  constructor
  · intro hz
    rw [hz,sub_self] at hu
    have h := (add_eq_zero_iff_of_nonneg hm₁ hm₂).mp (le_antisymm hu (add_nonneg hm₁ hm₂))
    have hsum := (mul_eq_zero.mp h.1).resolve_left hc₁.ne'
    have hpen := (mul_eq_zero.mp h.2).resolve_left hc₂.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nodeGap_nonneg _)] at hsum
    exact ⟨fun i => (nodeGap_zero_iff _).mp (hsum i (Finset.mem_univ _)),
      (totalPenalty_zero_iff X ha hk hb).mp hpen⟩
  · exact fun h => equality_of_coincident X ha b α h.1 h.2

/-- Strict attraction for 0 ≤ b ≤ b_att from only the two scalar inequalities. -/
theorem of_contact_and_endpoint (X : Fin K → State T) (ha : 0 ≤ a)
    (hK : 1 < K) (hlo : criticalAlpha K < α) (hhi : α < 0)
    (hb₀ : 0 ≤ b) (hb : b ≤ threshold a K α)
    (hcontact : ∀ i, epsilon₀ * nodeGap (X i) ≤ deficit (X i) (G 1))
    (hend : ∀ i, 0 ≤ deficit (X i) (w a (b₁ a))) :
    K * cAlpha K α * theta triTorus (w a b) ≤ multiEnergy a b α X ∧
      (multiEnergy a b α X = K * cAlpha K α * theta triTorus (w a b) ↔
        (∀ i, Triangular (X i)) ∧ Coincident X) :=
  of_scalar_margin X ha hK hlo hhi hb (fun i => scalar_nonneg_b _ ha
    (kappa_pos hK hlo hhi) hb₀ hb (hcontact i) (hend i))

lemma coefficient_ge (ha : 0 ≤ a) (hk : 0 < kappa K α) (hb : b ≤ threshold a K α) :
    delta a (cutoff K α) / 2 ≤ gapCoefficient a b := by
  have hh := hb.trans (threshold_lt_b₁ ha hk).le
  have hm : (b₁ a)⁻¹ ≤ moment a 1 0 := by
    rw [b₁_eq_moments ha,inv_inv]
    have hv : 0 ≤ 1-v := by
      rw [v,sub_nonneg,div_le_one (by positivity)]
      linarith [beta_bounds.2,Real.pi_gt_three]
    linarith only [moment_succ_lt ha one_pos 1,moment_succ_lt ha one_pos 2,
      moment_succ_lt ha one_pos 3,moment_succ_lt ha one_pos 4,
      mul_nonneg hv (moment_pos ha one_pos 1).le]
  refine (buffer ha hk hb).trans ?_
  have he : 1 - b / b₁ a = (b₁ a - b) * (b₁ a)⁻¹ := by
    rw [← div_eq_mul_inv, one_sub_div (b₁_pos ha).ne']
  rw [he,gapCoefficient]
  exact le_add_of_nonneg_of_le (mul_nonneg (b₁_pos ha).le
    (moment_one_sub_two_pos ha one_pos).le)
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hh))

/-- The entire strict attraction half-line using the same two rational
scalar estimates as the one-component lower bound. -/
theorem of_rational_gaps (X : Fin K → State T) (ha : 0 ≤ a)
    (hK : 1 < K) (hlo : criticalAlpha K < α) (hhi : α < 0)
    (hb : b ≤ threshold a K α)
    (hu : ∀ i t, 0 < t → t < 1 → epsilon₀ * nodeGap (X i) ≤ deficit (X i) (profile (U t)))
    (hw : ∀ i t, 0 < t → t < 1 → epsilon₀ * nodeGap (X i) ≤ deficit (X i) (profile (W t))) :
    K * cAlpha K α * theta triTorus (w a b) ≤ multiEnergy a b α X ∧
      (multiEnergy a b α X = K * cAlpha K α * theta triTorus (w a b) ↔
        (∀ i, Triangular (X i)) ∧ Coincident X) := by
  have hk := kappa_pos hK hlo hhi
  apply of_scalar_margin X ha hK hlo hhi hb
  intro i
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (coefficient_ge ha hk hb)
    (mul_nonneg (by norm_num [epsilon₀]) (nodeGap_nonneg _))).trans
    (integrate_gap _ ha (hb.trans (threshold_lt_b₁ ha hk).le) (hu i) (hw i))

/-- A constant tuple on the one-flux triangular torus always realizes
the claimed energy level. -/
theorem attained (K : ℕ) (ha : 0 ≤ a) (b α : ℝ) :
    K * cAlpha K α * theta triTorus (w a b) ∈ allMultiEnergies K a b α := by
  obtain ⟨u⟩ := state_nonempty triTorus
  exact ⟨_, fun _ => u, by rw [multiEnergy_const K u ha,energy_one_flux a b u triTorus_N]⟩

/-- The sharp minimum and all equality conditions, conditional on just
the two scalar rational estimates. -/
theorem strict_minimum_of_gaps (ha : 0 ≤ a) (hK : 1 < K)
    (hlo : criticalAlpha K < α) (hhi : α < 0) (hb : b ≤ threshold a K α)
    (hu : ∀ {S : Torus} (u : State S) t, 0 < t → t < 1 →
      epsilon₀ * nodeGap u ≤ deficit u (profile (U t)))
    (hw : ∀ {S : Torus} (u : State S) t, 0 < t → t < 1 →
      epsilon₀ * nodeGap u ≤ deficit u (profile (W t))) :
    IsLeast (allMultiEnergies K a b α) (K * cAlpha K α * theta triTorus (w a b)) ∧
      ∀ (S : Torus) (X : Fin K → State S),
        multiEnergy a b α X = K * cAlpha K α * theta triTorus (w a b) ↔
        (∀ i, Triangular (X i)) ∧ Coincident X := by
  refine ⟨⟨attained K ha b α, ?_⟩, fun S X => (of_rational_gaps X ha hK hlo hhi hb
    (fun i => hu (X i)) (fun i => hw (X i))).2⟩
  rintro _ ⟨S,X,rfl⟩
  exact (of_rational_gaps X ha hK hlo hhi hb (fun i => hu (X i)) (fun i => hw (X i))).1

end Vortex.Attractive
end
