import ExactCertificates.BlockValidation
import ExactCertificates.Interpolation

/-!
# The negative-sign interpolation constant

The trial inverse of the negative block has column sum at most 5. The
residual identity with the true block bounds its inverse norm by 6.
Using that estimate in the Schur complement gives the 424000 bound
for prescribed jets, including infinitely many nonzero tail data.
-/

namespace TriangularVortexLattices.ExactCertificates.Interpolation
noncomputable section
open SQ Pole BlockData Vortex.Schur

set_option maxHeartbeats 620000

/-- Only the negative half of the two matrix enclosures is needed here. -/
def NegativeEnclosure : Prop :=
  ∀ i j : FinIndex, |entry (-1) i j - center (centralRows false) i j| ≤ 1/10^14

private lemma neg_trial_bound (j : FinIndex) :
    (∑ i, |trial (cols false) i j|) ≤ 5 := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have h : ((colNorm negCols (serial j) : ℤ) : ℝ) ≤ 5 * (scale:ℝ) := by
    exact_mod_cast negative_norm (serial j)
  unfold colNorm at h
  simp only [Int.cast_sum,Int.cast_abs] at h
  simp only [trial,center,abs_div,abs_of_pos hs, ← Finset.sum_div]
  rw [sum_serial (fun n => |(val (cols false) (serial j) n : ℝ)|), div_le_iff₀ hs]
  exact h

theorem negative_finite_bound (h : NegativeEnclosure) (I : FiniteInverse (-1)) :
    ‖I.V‖ ≤ 6 := by
  let P := matrix (trial (cols false))
  let A := matrix (center (centralRows false))
  have hp : ‖P‖ ≤ 5 := matrix_norm _ (by norm_num) neg_trial_bound
  have hr : ‖1 - A.comp P‖ ≤ 1/10^18 := by
    unfold A P
    rw [matrix_residual]
    exact matrix_norm _ (by norm_num) (product_bound false)
  have hd : ‖M (-1) - A‖ ≤ 74/10^14 := by
    unfold A M
    rw [matrix_sub]
    apply matrix_norm _ (by norm_num)
    intro j
    refine (Finset.sum_le_sum (fun i _ => h i j)).trans ?_
    norm_num [finiteNodes_check.1]
  have he : ‖1 - (M (-1)).comp P‖ ≤ 1/20 := by
    rw [show 1 - (M (-1)).comp P = 1 - A.comp P - (M (-1) - A).comp P by
      rw [ContinuousLinearMap.sub_comp]; abel]
    refine (norm_sub_le _ _).trans ((add_le_add hr
      (((M (-1) - A).opNorm_comp_le _).trans
        (mul_le_mul hd hp (norm_nonneg _) (by norm_num)))).trans ?_)
    norm_num
  have hi : I.V = P + I.V.comp (1 - (M (-1)).comp P) := by
    apply ContinuousLinearMap.ext
    intro x
    change I.V x = P x + I.V (x - M (-1) (P x))
    rw [map_sub,I.left]
    abel
  calc
    ‖I.V‖ = ‖P + I.V.comp (1 - (M (-1)).comp P)‖ := congrArg norm hi
    _ ≤ 5 + 20 * (1/20) := (norm_add_le _ _).trans (add_le_add hp
      ((I.V.opNorm_comp_le _).trans (mul_le_mul I.bound he (norm_nonneg _) (by norm_num))))
    _ ≤ 6 := by norm_num

theorem negative_inverse_bound (h : NegativeEnclosure) (I : FiniteInverse (-1))
    (hσ : |(-1:ℝ)| = 1) :
    inverseBound ‖I.V‖ ‖B (-1)‖ ‖C (-1) hσ‖ (1/10^12) < 424000 := by
  have hv := negative_finite_bound h I
  unfold inverseBound
  have h₁ := add_le_add (le_refl (1:ℝ)) (mul_le_mul hv (B_norm hσ)
    (norm_nonneg _) (by norm_num))
  have h₂ := add_le_add (le_refl (1:ℝ)) (mul_le_mul (C_norm hσ) hv
    (norm_nonneg _) (by norm_num))
  exact (add_le_add hv (div_le_div_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (by norm_num)) (by norm_num :
      (0:ℝ) ≤ 1-1/10^12))).trans_lt (by norm_num)

/-- The negative sign in the interpolation assertion of §6.1. -/
theorem interpolate_minus (h : NegativeEnclosure) (I : FiniteInverse (-1))
    (v w : ℤ → ℝ) (hs : Summable (inputNorm v w)) :
    ∃ (P : RadialPair) (F : ℝ → ℝ),
      (∀ s, restore F s = P.f s - P.g s) ∧
      (∀ k : ℕ, ContDiff ℝ k F) ∧
      (∀ n ∈ nodes, F n = v n ∧ deriv F n = w n) ∧
      (∀ t : ℝ, 0 ≤ t → |iteratedDeriv 2 F t| / 2 ≤
        40145*424000*(∑' k, inputNorm v w k)) := by
  have hσ : |(-1:ℝ)| = 1 := by norm_num
  obtain ⟨f,t,hf,ht,hn⟩ := input_vectors v w hs
  obtain ⟨x,z,h₁,h₂,h₃,_⟩ := Vortex.Schur.solve (M (-1)) I.V (B (-1)) (C (-1) hσ) (E (-1))
    I.right I.left (eta_bound hσ I) (by norm_num) f t
  have hcoeff := h₃.trans (mul_le_mul (negative_inverse_bound h I hσ).le hn
    (by positivity) (by norm_num))
  have ha := join_norm x z
  refine ⟨synthesisPair ha, combined (-1) (join x z), ?_, combined_smooth ha (-1), ?_, ?_⟩
  · intro s
    rw [combined_restore ha]
    ring
  · intro m hm
    have hc (b : Bool) : coordinate (combined (-1) (join x z)) m b = datum v w m b := by
      have hs' := combined_coordinate ha (-1) m b
      by_cases hj : m ∈ finiteNodes
      · have he := finite_action (-1) x z (⟨m,hj⟩,b)
        rw [h₁,hf] at he
        exact hs'.unique he
      · have he := tail_action hσ x z (⟨m,hm,hj⟩,b)
        rw [h₂,ht] at he
        exact hs'.unique he
    have hq := (by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hm.2)
    have hne : Real.exp (jetRate m * m) / nodeQ (m%36) ≠ 0 := by positivity
    let H := combined (-1) (join x z)
    have hv : H m = v m := mul_left_cancel₀ hne (hc false)
    have hd : deriv H m + jetShift m * H m = w m + jetShift m * v m :=
      mul_left_cancel₀ hne (hc true)
    rw [hv] at hd
    exact ⟨hv, add_right_cancel hd⟩
  · intro u hu
    exact (combined_curvature ha hσ hu).trans
      ((mul_le_mul_of_nonneg_left hcoeff (by norm_num : (0:ℝ) ≤ 40145)).trans_eq (by ring))

end
end TriangularVortexLattices.ExactCertificates.Interpolation

