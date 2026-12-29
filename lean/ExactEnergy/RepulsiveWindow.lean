import ExactEnergy.RepulsiveEndpoints
import Vortex.IntegrateGap

/-!
# Affine interpolation across the repulsive window

The same two signed integrals govern all b. The affine coefficient is
strictly positive throughout the closed interval, and vanishing of the
two families of profile deficits implies equality even outside it.
-/

noncomputable section
open SQ SQ.Torus MeasureTheory Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open scoped Real

namespace Vortex

variable {T : Torus} {K : ℕ} {a b d c α : ℝ}

def windowParameter (a d b : ℝ) := (b-bMinus a d) / (bPlus a d-bMinus a d)

/-- The affine function P_K from (multierror). -/
def windowCoefficient (a d b : ℝ) :=
  (1 - windowParameter a d b) * 20 + windowParameter a d b * (bPlus a d * moment a d 1)

lemma windowParameter_mem (ha : 0 ≤ a) (hd : 0 < d) (hb₀ : bMinus a d ≤ b)
    (hb₁ : b ≤ bPlus a d) : windowParameter a d b ∈ Icc (0:ℝ) 1 := by
  have hp := sub_pos.mpr ((bMinus_neg ha hd).trans (bPlus_pos ha hd))
  exact ⟨div_nonneg (sub_nonneg.mpr hb₀) hp.le, (div_le_one hp).mpr (by linarith)⟩

lemma windowCoefficient_minus (a d : ℝ) : windowCoefficient a d (bMinus a d) = 20 := by
  simp [windowCoefficient,windowParameter]

lemma windowCoefficient_plus (ha : 0 ≤ a) (hd : 0 < d) :
    windowCoefficient a d (bPlus a d) = bPlus a d * moment a d 1 := by
  have hp := sub_pos.mpr ((bMinus_neg ha hd).trans (bPlus_pos ha hd))
  simp [windowCoefficient,windowParameter,div_self hp.ne']

theorem windowCoefficient_pos (ha : 0 ≤ a) (hd : 0 < d) (hb₀ : bMinus a d ≤ b)
    (hb₁ : b ≤ bPlus a d) : 0 < windowCoefficient a d b := by
  obtain ⟨hl,hu⟩ := windowParameter_mem ha hd hb₀ hb₁
  rw [windowCoefficient]
  rcases hl.eq_or_lt with h|h
  · norm_num [← h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) (by norm_num))
    (mul_pos h (mul_pos (bPlus_pos ha hd) (moment_pos ha hd 1)))

lemma multiDeficit_window (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a) (b : ℝ) :
    multiDeficit X (fun x => w a b (K*x)) =
      (1 - windowParameter a K b) * multiDeficit X (fun x => w a (bMinus a K) (K*x)) +
      windowParameter a K b * multiDeficit X (fun x => w a (bPlus a K) (K*x)) := by
  have hk : (0:ℝ) < K := by positivity
  have hp := sub_pos.mpr ((bMinus_neg ha hk).trans (bPlus_pos ha hk))
  have he : windowParameter a K b * (bPlus a K - bMinus a K) = b - bMinus a K :=
    div_mul_cancel₀ _ hp.ne'
  simp only [multiDeficit_affine X hK ha]
  linear_combination multiDeficit X (Repulsive.dipoleProfile a K) * he

lemma multiEnergy_sub_theta (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a) (b : ℝ) :
    multiEnergy a b 1 X - (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x)) =
      (K:ℝ)^2 * multiDeficit X (fun x => w a b (K*x)) := by
  rw [multiDeficit,(multiEnergy_integral X hK ha b).2,mul_sub,mul_div_cancel₀ _ (by positivity)]

/-- Exact coefficient of a common lower bound from both rational families. -/
theorem integrate_multiGap (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a)
    (hb₀ : bMinus a K ≤ b) (hb₁ : b ≤ bPlus a K)
    (hp : ∀ t, 0 < t → t < 1 → c ≤ multiDeficit X (multiProfile K (TPlus t)))
    (hm : ∀ t, 0 < t → t < 1 → c ≤ multiDeficit X (multiProfile K (TMinus t))) :
    (K:ℝ)^2 * windowCoefficient a K b * c ≤
      multiEnergy a b 1 X - (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x)) := by
  have hk : (0:ℝ) < K := by positivity
  obtain ⟨hl,hu⟩ := windowParameter_mem ha hk hb₀ hb₁
  rw [multiEnergy_sub_theta X hK ha,multiDeficit_window X hK ha,windowCoefficient,
    mul_assoc,add_mul,mul_assoc _ 20,mul_assoc _ (bPlus a K * moment a K 1)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (multiDeficit_lower_TMinus X hK ha hm)
      (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (multiDeficit_lower_TPlus X hK ha hp) hl))
    (sq_nonneg _)

/-- Profile equality passes through the signed mixture, with no restriction on b. -/
theorem multiEnergy_eq_of_profiles_zero (X : Fin K → State T) (hK : 0 < K)
    (ha : 0 ≤ a) (b : ℝ)
    (hp : ∀ t, 0 < t → t < 1 → multiDeficit X (multiProfile K (TPlus t)) = 0)
    (hm : ∀ t, 0 < t → t < 1 → multiDeficit X (multiProfile K (TMinus t)) = 0) :
    multiEnergy a b 1 X = (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x)) := by
  have ep :
      (fun z => s z * multiDeficit X (multiProfile K (TPlus (s z))) * lambdaDensity a K z)
      =ᵐ[volume.restrict (Ioi 0)] (fun _ => (0:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    simp [hp _ (s_pos hz) (s_lt_one hz)]
  have em : (fun z => multiDeficit X (multiProfile K (TMinus (s z))) * lambdaDensity a K z)
      =ᵐ[volume.restrict (Ioi 0)] (fun _ => (0:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    simp [hm _ (s_pos hz) (s_lt_one hz)]
  rw [← sub_eq_zero, multiEnergy_sub_theta X hK ha, multiDeficit_window X hK ha,
    (multiDeficit_integral_TPlus X hK ha).2,(multiDeficit_integral_TMinus X hK ha).2,
    integral_congr_ae ep,integral_congr_ae em]
  simp

/-- The benchmark (interenergy) with the unscaled individual and
the scaled total contributions. -/
def interEnergy (K : ℕ) (a b α : ℝ) :=
  (1-α) * K * theta triTorus (w a b) + α * (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x))

theorem multiEnergy_sub_interEnergy (X : Fin K → State T) (ha : 0 ≤ a) (b α : ℝ) :
    multiEnergy a b α X - interEnergy K a b α =
      (1-α) * (∑ i, (energy a b (X i) - theta triTorus (w a b))) +
      α * (multiEnergy a b 1 X - (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x))) := by
  rw [multiEnergy_affine X ha,interEnergy,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Combining (multierror) with the scalar gaps for general 0 ≤ α ≤ 1. -/
theorem repulsive_of_rational_gaps (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a)
    (hb₀ : bMinus a K ≤ b) (hb₁ : b ≤ bPlus a K) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (r : Fin K → ℝ)
    (hu : ∀ i t, 0 < t → t < 1 → r i ≤ deficit (X i) (profile (U t)))
    (hw : ∀ i t, 0 < t → t < 1 → r i ≤ deficit (X i) (profile (W t)))
    (hp : ∀ t, 0 < t → t < 1 → c ≤ multiDeficit X (multiProfile K (TPlus t)))
    (hm : ∀ t, 0 < t → t < 1 → c ≤ multiDeficit X (multiProfile K (TMinus t))) :
    (1-α) * (gapCoefficient a b * ∑ i, r i) +
      α * ((K:ℝ)^2 * windowCoefficient a K b * c) ≤ multiEnergy a b α X - interEnergy K a b α := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hb := hb₁.trans (bPlus_lt_b₁ ha hk).le
  rw [multiEnergy_sub_interEnergy X ha,Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => integrate_gap _ ha hb (hu i) (hw i))) (sub_nonneg.mpr hα'))
    (mul_le_mul_of_nonneg_left (integrate_multiGap X hK ha hb₀ hb₁ hp hm) hα)

end Vortex
end
