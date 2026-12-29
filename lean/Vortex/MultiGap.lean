import Vortex.Bilateral
import ExactFourier.Mixed

/-!
# The three terms of the multicomponent stability error

All weights are integrable with respect to both infinite measures, using
their pairing with a Gaussian. The zero set is determined at each atom.
-/

noncomputable section
open SQ SQ.Torus MeasureTheory Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open scoped Real Classical ENNReal
namespace Vortex

variable {T : Torus} {K : ℕ}

def multiGap (U : Fin K → State T) :=
  (∫ z, radialTest shellWeight z ∂directMeasure U K) +
  (∫ z, radialTest shellWeight z ∂dualMeasure U K) +
  stabilityWeight 0 * (overlapMass U - 1)

lemma shell_radial_nonneg (z : ℂ) : 0 ≤ radialTest shellWeight z :=
  shellWeight_nonneg (sq_nonneg _)

lemma shell_radial_measurable : Measurable (radialTest shellWeight) := by
  have hd : Measurable (fun z : ℂ => integerDist shells (beta * ‖z‖^2)) :=
    (Metric.continuous_infDist_pt ((Int.cast : ℤ → ℝ) '' shells)).measurable.comp
      (show Measurable (fun z : ℂ => beta * ‖z‖^2) by fun_prop)
  unfold radialTest shellWeight
  simp_rw [stabilityWeight_eq]
  apply Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop)) measurable_const
  have hv : Measurable (fun z : ℂ => Real.exp (-(beta * ‖z‖^2)) / (1 + beta * ‖z‖^2) * (4/3)) :=
    ((show Measurable (fun z : ℂ => Real.exp (-(beta * ‖z‖^2))) by fun_prop).div
      (show Measurable (fun z : ℂ => (1:ℝ) + beta * ‖z‖^2) by fun_prop)).mul_const _
  exact Measurable.mul (by fun_prop) (hv.mul (hd.pow_const 2))

lemma integrable_shell {μ : Measure ℂ}
    (h : Integrable (radialTest (G ((17/50)*beta))) μ) :
    Integrable (radialTest shellWeight) μ := by
  apply Integrable.mono' (h.mul_const 12) shell_radial_measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (shell_radial_nonneg z)]
    exact shellWeight_le (sq_nonneg _)

theorem shell_integrals (U : Fin K → State T) (hK : 0 < K) :
    Integrable (radialTest shellWeight) (directMeasure U K) ∧
    Integrable (radialTest shellWeight) (dualMeasure U K) := by
  let c : ℝ := (17/50)*beta
  have hc : 0 < c := by have := beta_pos; unfold c; positivity
  have hm := measures_pairing U (by positivity : (0:ℝ) < K)
  refine ⟨integrable_shell (hm (gaussianPair _ hc)).1, integrable_shell ?_⟩
  have h := (hm (gaussianPair _ (inv_pos.mpr hc))).2.1.const_mul c⁻¹
  change Integrable (fun x : ℂ => G c (‖x‖^2)) _
  simpa only [radialTest, gaussianPair,inv_inv,inv_mul_cancel_left₀ hc.ne'] using h

private theorem atoms_shell_iff (x : Label → ℂ) (p : Label → ℝ) (hp : ∀ k, 0 ≤ p k)
    (h : Integrable (radialTest shellWeight) (atoms x p)) :
    (∫ z, radialTest shellWeight z ∂atoms x p) = 0 ↔
      ∀ k, p k ≠ 0 → shellWeight (‖x k‖^2) = 0 := by
  unfold atoms at h
  have hs := hasSum_integral_sum_dirac (fun k => ENNReal.ofReal_ne_top) h.summable_of_dirac
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul, radialTest] at hs
  have hn (k : Label) : 0 ≤ p k * shellWeight (‖x k‖^2) :=
    mul_nonneg (hp k) (shell_radial_nonneg _)
  constructor
  · intro he k hk
    have hl := hs.summable.le_tsum k (fun l _ => hn l)
    rw [hs.tsum_eq, show (∫ z, shellWeight (‖z‖^2) ∂Measure.sum
      (fun k => ENNReal.ofReal (p k) • Measure.dirac (x k))) = 0 from he] at hl
    exact (mul_eq_zero.mp (le_antisymm hl (hn k))).resolve_left hk
  · intro he
    refine hs.unique (hasSum_zero.congr_fun fun k => ?_)
    by_cases hk : p k = 0
    · simp [hk]
    · simp [he k hk]

theorem direct_shell_iff (U : Fin K → State T) (hK : 0 < K) :
    (∫ z, radialTest shellWeight z ∂directMeasure U K) = 0 ↔ DirectShells U := by
  have hk : 0 < (K:ℝ) := by positivity
  rw [directMeasure, atoms_shell_iff _ _ (fun _ => by positivity) (shell_integrals U hK).1]
  have hn (k : Label) : ‖(Real.sqrt (K:ℝ))⁻¹ • freq T k‖^2 = sk T k / (K:ℝ) := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,Real.sq_sqrt hk.le,
      freq_norm,sk,div_eq_inv_mul]
  simp_rw [hn]
  have hp (k : Label) : ‖totalAmp U k‖^2 / (K:ℝ)^2 ≠ 0 ↔ totalAmp U k ≠ 0 := by
    simp [div_eq_zero_iff,hk.ne']
  simp_rw [hp]
  constructor
  · intro h k h₀ h₁
    exact (shellWeight_eq_zero (div_pos (sk_pos T h₀) hk)).mp (h k h₁)
  · intro h k h₁
    by_cases h₀ : k = 0
    · simp [h₀]
    exact (shellWeight_eq_zero (div_pos (sk_pos T h₀) hk)).mpr (h k h₀ h₁)

theorem dual_shell_iff (U : Fin K → State T) (hK : 0 < K) :
    (∫ z, radialTest shellWeight z ∂dualMeasure U K) = 0 ↔ MixedShells U := by
  have hk : 0 < (K:ℝ) := by positivity
  have hi := integrable_finsetSum_measure.mp (show Integrable (radialTest shellWeight)
    (∑ i, ∑ j, pairMeasure (U i) (U j) K K) from (shell_integrals U hK).2)
  have hj i := integrable_finsetSum_measure.mp (hi i (Finset.mem_univ i))
  have hn (μ : Measure ℂ) : 0 ≤ ∫ z, radialTest shellWeight z ∂μ :=
    integral_nonneg shell_radial_nonneg
  rw [dualMeasure,integral_finsetSum_measure hi,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hn _)]
  unfold MixedShells
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr'
  intro i
  rw [integral_finsetSum_measure (hj i), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hn _)]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr'
  intro j
  rw [pairMeasure, atoms_shell_iff _ _ (fun _ => by positivity) (hj i j (Finset.mem_univ _))]
  apply forall_congr'
  intro k
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,Real.sq_sqrt hk.le]
  by_cases hz : mixedFreq (U i) (U j) k = 0
  · simp [hz]
  have hp := mul_pos hk (pow_pos (norm_pos_iff.mpr hz) 2)
  simp [div_eq_zero_iff,hk.ne',hz,shellWeight_eq_zero hp]

lemma stabilityWeight_origin_pos : 0 < stabilityWeight 0 := by
  have hd : integerDist shells 0 ≠ 0 := by
    rw [Ne, integerDist_zero_iff ⟨_,square_mem_shells (m := 1) one_pos⟩]
    rintro ⟨n,hn,he⟩
    exact (ne_of_lt (show (0:ℝ) < n by exact_mod_cast hn.1)) he
  rw [stabilityWeight_eq]
  positivity

theorem multiGap_nonneg (U : Fin K → State T) (hK : 0 < K) : 0 ≤ multiGap U :=
  add_nonneg (add_nonneg (integral_nonneg shell_radial_nonneg) (integral_nonneg shell_radial_nonneg))
    (mul_nonneg stabilityWeight_origin_pos.le (sub_nonneg.mpr (overlapMass_ge_one U hK)))

theorem multiGap_eq_zero (U : Fin K → State T) (hK : 0 < K) :
    multiGap U = 0 ↔ SameOrthogonal U ∧ DirectShells U ∧ MixedShells U := by
  have h (μ : Measure ℂ) : 0 ≤ ∫ z, radialTest shellWeight z ∂μ :=
    integral_nonneg shell_radial_nonneg
  rw [multiGap, add_eq_zero_iff_of_nonneg (add_nonneg (h _) (h _))
    (mul_nonneg stabilityWeight_origin_pos.le (sub_nonneg.mpr (overlapMass_ge_one U hK))),
    add_eq_zero_iff_of_nonneg (h _) (h _), mul_eq_zero, or_iff_right stabilityWeight_origin_pos.ne',
    sub_eq_zero,overlapMass_eq_one U hK,direct_shell_iff U hK,dual_shell_iff U hK,and_comm]

theorem interlaced_iff_gaps (U : Fin K → State T) (hK : K = 3 ∨ K = 4 ∨ K = 7) :
    Interlaced U ↔ (∀ i, shellGap (U i) = 0) ∧ multiGap U = 0 := by
  have hk : 0 < K := by omega
  simp_rw [shellGap_zero_iff,multiGap_eq_zero U hk]
  exact ⟨fun h => ⟨h.triangular,h.conditions⟩,fun h =>
    interlaced_of_shells U hK h.1 (h.2.2.1.total hk)⟩

end Vortex
