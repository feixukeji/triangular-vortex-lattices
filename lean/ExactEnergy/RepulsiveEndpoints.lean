import ExactEnergy.RepulsiveMixture

/-!
# Integrating the two endpoint certificates

The endpoint identities hold for every tuple, independently of the sign of
either rational profile. An arbitrary common lower bound passes through
the positive mixture with the exact coefficients 20 and b₊ M₁.
-/

noncomputable section
open SQ SQ.Torus MeasureTheory Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open scoped Real

namespace Vortex

variable {T : Torus} {K : ℕ} {a d c : ℝ}

lemma multiDeficit_integral_TMinus (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a) :
    IntegrableOn (fun z => multiDeficit X (multiProfile K (TMinus (s z))) *
      lambdaDensity a K z) (Ioi 0) ∧
    multiDeficit X (fun x => w a (bMinus a K) (K*x)) =
      |bMinus a K| * ∫ z in Ioi (0:ℝ), multiDeficit X (multiProfile K (TMinus (s z))) *
        lambdaDensity a K z := by
  have hk : (0:ℝ) < K := by positivity
  have hi := (integrableOn_lambdaDensity ha hk).const_mul (1/20 * multiDeficit X (G K))
  obtain ⟨hj,hU⟩ := multiDeficit_integral_U X hK ha
  have he :
      (fun z => 1/20 * multiDeficit X (G K) * lambdaDensity a K z +
        multiDeficit X (multiProfile K (U (s z))) * lambdaDensity a K z) =ᵐ[volume.restrict (Ioi 0)]
      (fun z => multiDeficit X (multiProfile K (TMinus (s z))) * lambdaDensity a K z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [multiDeficit_TMinus X hK (s_pos hz) (s_lt_one hz),add_mul]
  refine ⟨(hi.add hj).congr he, ?_⟩
  have hm : (∫ z in Ioi (0:ℝ), lambdaDensity a K z) = moment a K 0 := by simp [moment]
  rw [← integral_congr_ae he,integral_add hi hj,integral_const_mul,hm,hU,
    multiDeficit_affine X hK ha,abs_of_neg (bMinus_neg ha hk),bMinus]
  have hp := moment_pos ha hk 0
  field_simp
  ring

lemma multiDeficit_integral_TPlus (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a) :
    IntegrableOn (fun z => s z * multiDeficit X (multiProfile K (TPlus (s z))) *
      lambdaDensity a K z) (Ioi 0) ∧
    multiDeficit X (fun x => w a (bPlus a K) (K*x)) =
      bPlus a K * ∫ z in Ioi (0:ℝ), s z * multiDeficit X (multiProfile K (TPlus (s z))) *
        lambdaDensity a K z := by
  have hk : (0:ℝ) < K := by positivity
  have h₀ := integrableOn_moment ha hk 0
  have h₁ := (integrableOn_moment ha hk 1).const_mul (1/4)
  have hi := (h₀.fun_add h₁).const_mul (multiDeficit X (G K))
  obtain ⟨hj,hU⟩ := multiDeficit_integral_U X hK ha
  have he :
      (fun z => multiDeficit X (G K) * (s z ^ 0 * lambdaDensity a K z +
        1/4 * (s z ^ 1 * lambdaDensity a K z)) -
        multiDeficit X (multiProfile K (U (s z))) * lambdaDensity a K z) =ᵐ[volume.restrict (Ioi 0)]
      (fun z => s z * multiDeficit X (multiProfile K (TPlus (s z))) * lambdaDensity a K z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [multiDeficit_TPlus X hK (s_pos hz) (s_lt_one hz)]
    ring
  refine ⟨(hi.sub hj).congr he, ?_⟩
  rw [← integral_congr_ae he,integral_sub hi hj,integral_const_mul,
    integral_add h₀ h₁,integral_const_mul,← moment,← moment,hU,
    multiDeficit_affine X hK ha,bPlus]
  have hp : 0 < moment a K 0 + moment a K 1 / 4 :=
    add_pos (moment_pos ha hk 0) (div_pos (moment_pos ha hk 1) (by norm_num))
  have hv := one_div_mul_cancel hp.ne'
  linear_combination -multiDeficit X (G K) * hv

lemma multiDeficit_lower_TMinus (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a)
    (hm : ∀ t, 0 < t → t < 1 → c ≤ multiDeficit X (multiProfile K (TMinus t))) :
    20 * c ≤ multiDeficit X (fun x => w a (bMinus a K) (K*x)) := by
  have hk : (0:ℝ) < K := by positivity
  obtain ⟨hi,he⟩ := multiDeficit_integral_TMinus X hK ha
  rw [he]
  have h : 20 * c = |bMinus a K| * (c * moment a K 0) := by
    have hp := moment_pos ha hk 0
    rw [abs_of_neg (bMinus_neg ha hk),bMinus]
    field_simp
  rw [h,moment,← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply integral_mono_ae ((integrableOn_moment ha hk 0).const_mul c) hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  simp only [pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_right (hm _ (s_pos hz) (s_lt_one hz)) (lambdaDensity_pos a hk hz).le

lemma multiDeficit_lower_TPlus (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a)
    (hp : ∀ t, 0 < t → t < 1 → c ≤ multiDeficit X (multiProfile K (TPlus t))) :
    bPlus a K * moment a K 1 * c ≤ multiDeficit X (fun x => w a (bPlus a K) (K*x)) := by
  have hk : (0:ℝ) < K := by positivity
  obtain ⟨hi,he⟩ := multiDeficit_integral_TPlus X hK ha
  rw [he,mul_assoc,moment,← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (bPlus_pos ha hk).le
  apply integral_mono_ae ((integrableOn_moment ha hk 1).mul_const c) hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [pow_one,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hp _ (s_pos hz) (s_lt_one hz)) (s_pos hz).le) (lambdaDensity_pos a hk hz).le

end Vortex
end
