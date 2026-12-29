import ExactEnergy.RepulsiveProfiles

/-!
# Dipolar mixture on the two Fourier measures

Fubini is applied to the actual direct and triangular measures.
The interpolation hypotheses never enter this integral computation.
-/

noncomputable section
open SQ SQ.Torus MeasureTheory Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open scoped Real

namespace Vortex

variable {T : Torus} {K : ℕ} {a d t : ℝ} {μ : Measure ℂ}

namespace Repulsive

def dipoleProfile (a d x : ℝ) := G d x * F a (√d * √x)

lemma integral_U [SFinite μ] (hm : Integrable (radialTest (major d)) μ)
    (ha : 0 ≤ a) (hd : 0 < d) :
    Integrable (radialTest (dipoleProfile a d)) μ ∧
    IntegrableOn (fun z => (∫ y, radialTest (multiProfile d (U (s z))) y ∂μ) *
      lambdaDensity a d z) (Ioi 0) ∧
    (∫ z in Ioi (0:ℝ), (∫ y, radialTest (multiProfile d (U (s z))) y ∂μ) *
      lambdaDensity a d z) = ∫ y, radialTest (dipoleProfile a d) y ∂μ := by
  let f := fun (y : ℂ) (z : ℝ) =>
    radialTest (multiProfile d (U (s z))) y * lambdaDensity a d z
  have hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioi 0))) := by
    apply (hm.mul_prod (integrableOn_lambdaDensity ha hd)).mono'
    · unfold Function.uncurry f radialTest multiProfile U D s G lambdaDensity
      fun_prop
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioi)] with p hp
    change ‖radialTest (multiProfile d (U (s p.2))) p.1 * lambdaDensity a d p.2‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (lambdaDensity_pos a hd hp).le]
    exact mul_le_mul_of_nonneg_right (U_bound (s_pos hp) (s_lt_one hp) _ _)
      (lambdaDensity_pos a hd hp).le
  have he (y : ℂ) : (∫ z in Ioi (0:ℝ), f y z) = radialTest (dipoleProfile a d) y := by
    simp only [f,radialTest,multiProfile,dipoleProfile,Real.sqrt_sq (norm_nonneg _),
      mul_assoc,integral_const_mul,F_sqrt_mul_eq_U_integral ha hd (norm_nonneg y)]
  have hj := hi.integral_prod_left
  have hk := hi.integral_prod_right
  have h := integral_integral_swap hi
  simp only [Function.uncurry_apply_pair,he] at hj
  simp only [Function.uncurry_apply_pair,f,integral_mul_const] at hk
  simp_rw [he] at h
  simp only [f,integral_mul_const] at h
  exact ⟨hj,hk,h.symm⟩

lemma integral_TPlus (hm : Integrable (radialTest (major d)) μ) (ht : 0 < t) (ht' : t < 1) :
    t * (∫ z, radialTest (multiProfile d (TPlus t)) z ∂μ) =
      (1 + t/4) * (∫ z, radialTest (G d) z ∂μ) -
        ∫ z, radialTest (multiProfile d (U t)) z ∂μ := by
  rw [← integral_const_mul,← integral_const_mul,← integral_sub
    ((gauss hm).const_mul _) (profileU hm ht ht')]
  exact integral_congr_ae (Filter.Eventually.of_forall (plus_identity d ht ht'))

lemma integral_TMinus (hm : Integrable (radialTest (major d)) μ) (ht : 0 < t) (ht' : t < 1) :
    (∫ z, radialTest (multiProfile d (TMinus t)) z ∂μ) =
      1 / 20 * (∫ z, radialTest (G d) z ∂μ) +
        ∫ z, radialTest (multiProfile d (U t)) z ∂μ := by
  rw [← integral_const_mul,← integral_add ((gauss hm).const_mul _) (profileU hm ht ht')]
  exact integral_congr_ae (Filter.Eventually.of_forall (minus_identity d t))

lemma integral_w [SFinite μ] (hm : Integrable (radialTest (major d)) μ)
    (ha : 0 ≤ a) (hd : 0 < d) (b : ℝ) :
    (∫ z, radialTest (fun x => w a b (d*x)) z ∂μ) = (∫ z, radialTest (G d) z ∂μ) -
      b * ∫ z, radialTest (dipoleProfile a d) z ∂μ := by
  rw [← integral_const_mul,← integral_sub (gauss hm) ((integral_U hm ha hd).1.const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [radialTest,w,dipoleProfile,G,mul_one,Real.sqrt_mul hd.le,mul_assoc]
  ring

end Repulsive

open Repulsive

lemma multiDeficit_TPlus (X : Fin K → State T) (hK : 0 < K) (ht : 0 < t) (ht' : t < 1) :
    t * multiDeficit X (multiProfile K (TPlus t)) =
      (1 + t/4) * multiDeficit X (G K) - multiDeficit X (multiProfile K (U t)) := by
  simp only [multiDeficit,theta_integral,mul_sub,
    integral_TPlus (direct_major X hK) ht ht',
    integral_TPlus (triangular_major (show (0:ℝ) < K by positivity)) ht ht']
  ring

lemma multiDeficit_TMinus (X : Fin K → State T) (hK : 0 < K) (ht : 0 < t) (ht' : t < 1) :
    multiDeficit X (multiProfile K (TMinus t)) =
      1 / 20 * multiDeficit X (G K) + multiDeficit X (multiProfile K (U t)) := by
  simp only [multiDeficit,theta_integral,integral_TMinus (direct_major X hK) ht ht',
    integral_TMinus (triangular_major (show (0:ℝ) < K by positivity)) ht ht']
  ring

theorem multiDeficit_integral_U (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a) :
    IntegrableOn (fun z => multiDeficit X (multiProfile K (U (s z))) *
      lambdaDensity a K z) (Ioi 0) ∧
    (∫ z in Ioi (0:ℝ), multiDeficit X (multiProfile K (U (s z))) *
      lambdaDensity a K z) = multiDeficit X (dipoleProfile a K) := by
  have hk : (0:ℝ) < K := by positivity
  let : SFinite (directMeasure X K) := by unfold directMeasure atoms; infer_instance
  obtain ⟨_,hd,he⟩ := integral_U (direct_major X hK) ha hk
  obtain ⟨_,ht,hf⟩ := integral_U (triangular_major hk) ha hk
  simp only [multiDeficit,theta_integral,sub_mul]
  exact ⟨hd.sub ht,by rw [integral_sub hd ht,he,hf]⟩

theorem multiDeficit_affine (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a) (b : ℝ) :
    multiDeficit X (fun x => w a b (K*x)) =
      multiDeficit X (G K) - b * multiDeficit X (dipoleProfile a K) := by
  have hk : (0:ℝ) < K := by positivity
  let : SFinite (directMeasure X K) := by unfold directMeasure atoms; infer_instance
  simp only [multiDeficit,theta_integral, integral_w (direct_major X hK) ha hk,
    integral_w (triangular_major hk) ha hk]
  ring

end Vortex
end
