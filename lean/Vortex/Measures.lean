import Vortex.Cosets
import Vortex.Dilation

/-!
# The two positive Fourier measures of a condensate mixture

We pair the two measures with every radial Fourier pair, proving
integrability on both sides. The normalization parameter d is arbitrary
and positive. We also compute the exact mass at zero after taking d = K.
-/
open SQ SQ.Torus MeasureTheory
open scoped Real ComplexConjugate Classical ENNReal
noncomputable section
namespace Vortex
set_option maxHeartbeats 550000

variable {T : Torus} {K : ℕ}

def radialTest (f : ℝ → ℝ) (z : ℂ) := f (‖z‖^2)

theorem direct_integral (U : Fin K → State T) {d : ℝ} (hd : 0 < d)
    (f : ℝ → ℝ)
    (hs : Summable (fun k => f (sk T k / d) * ‖totalAmp U k‖^2)) :
    Integrable (radialTest f) (directMeasure U d) ∧
    (∫ z, radialTest f z ∂directMeasure U d) =
      (∑' k, f (sk T k / d) * ‖totalAmp U k‖^2) / (K:ℝ)^2 := by
  have he (k : Label) : radialTest f ((Real.sqrt d)⁻¹ • freq T k) *
      (‖totalAmp U k‖^2 / (K:ℝ)^2) = f (sk T k / d) * ‖totalAmp U k‖^2 / (K:ℝ)^2 := by
    rw [radialTest,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
      Real.sq_sqrt hd.le,freq_norm,← div_eq_inv_mul,sk,mul_div_assoc]
  have H := atoms_integral (fun k => (Real.sqrt d)⁻¹ • freq T k)
    (fun k => ‖totalAmp U k‖^2 / (K:ℝ)^2) (fun k => by positivity) (radialTest f)
    ((hs.div_const _).congr fun k => (he k).symm)
  refine ⟨H.1,H.2.trans ?_⟩
  simp_rw [he,tsum_div_const]

private theorem mixed_integral (u v : State T) (K : ℕ) {d : ℝ} (hd : 0 < d)
    (P : RadialPair) :
    Integrable (radialTest P.g) (pairMeasure u v K d) ∧
    HasSum (fun k : Label => (P.f (sk T k / d) : ℂ) * PA u.u v.u k / (K:ℂ)^2)
      ((∫ z, radialTest P.g z ∂pairMeasure u v K d : ℝ) : ℂ) := by
  let R := dilate P hd
  obtain ⟨hf,hg,h⟩ := identity_P (phaseShift u v) (phaseShift_spec u v) R u.u v.u
  have he (k : Label) : radialTest P.g (Real.sqrt d • mixedFreq u v k) *
      (d * ‖mixedAmp u v k‖^2 / (K:ℝ)^2) =
      R.g (‖phaseShift u v + T.ak k‖^2) * ‖mixedAmp u v k‖^2 / (K:ℝ)^2 := by
    rw [radialTest,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow, Real.sq_sqrt hd.le,
      mixedFreq,norm_mul,norm_neg,Complex.norm_I,one_mul]
    dsimp only [R,dilate]
    ring
  have H := atoms_integral (fun k => Real.sqrt d • mixedFreq u v k)
    (fun k => d * ‖mixedAmp u v k‖^2 / (K:ℝ)^2) (fun k => by positivity) (radialTest P.g)
    ((hg.div_const _).congr fun k => (he k).symm)
  have e := H.2
  simp_rw [he,tsum_div_const] at e
  refine ⟨H.1, ?_⟩
  rw [pairMeasure, e, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hsum := hf.hasSum
  rw [h] at hsum
  exact hsum.div_const _

lemma sum_PA (U : Fin K → State T) (k : Label) :
    ∑ i, ∑ j, PA (U i).u (U j).u k = (‖totalAmp U k‖^2 : ℝ) := by
  rw [totalAmp, Complex.ofReal_pow, ← Complex.mul_conj',map_sum,Finset.sum_mul]
  simp only [PA,Finset.mul_sum]

theorem measures_pairing (U : Fin K → State T) {d : ℝ} (hd : 0 < d) (P : RadialPair) :
    Integrable (radialTest P.f) (directMeasure U d) ∧
    Integrable (radialTest P.g) (dualMeasure U d) ∧
    (∫ z, radialTest P.f z ∂directMeasure U d) = ∫ z, radialTest P.g z ∂dualMeasure U d := by
  have hs : Summable (fun k => P.f (sk T k / d) * ‖totalAmp U k‖^2) := by
    have h := summable_radial_ak (T := T) (dilate P hd).decay_f
    apply Summable.of_norm_bounded (h.norm.mul_right ((K:ℝ)^2))
    intro k
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_totalAmp_le U k) 2)
      (norm_nonneg _)
  obtain ⟨hi,he⟩ := direct_integral U hd P.f hs
  have hj (i j : Fin K) := mixed_integral (U i) (U j) K hd P
  have ht (i : Fin K) : Integrable (radialTest P.g) (∑ j, pairMeasure (U i) (U j) K d) :=
    integrable_finsetSum_measure.mpr fun j _ => (hj i j).1
  refine ⟨hi,integrable_finsetSum_measure.mpr (fun i _ => ht i), ?_⟩
  rw [he,dualMeasure,integral_finsetSum_measure (fun i _ => ht i)]
  have hI (i : Fin K) : (∫ z, radialTest P.g z ∂∑ j, pairMeasure (U i) (U j) K d) =
      ∑ j, ∫ z, radialTest P.g z ∂pairMeasure (U i) (U j) K d :=
    integral_finsetSum_measure fun j _ => (hj i j).1
  simp_rw [hI]
  have h : HasSum (fun k => ∑ i, ∑ j,
      (P.f (sk T k / d) : ℂ) * PA (U i).u (U j).u k / (K:ℂ)^2)
      (∑ i, ∑ j, ((∫ z, radialTest P.g z ∂pairMeasure (U i) (U j) K d : ℝ) : ℂ)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => (hj i j).2
  simp_rw [← Finset.sum_div, ← Finset.mul_sum, sum_PA] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum,← h.tsum_eq,tsum_div_const]

/-- Equal phases are required to contribute at the origin. -/
def overlapMass (U : Fin K → State T) : ℝ :=
  (∑ i, ∑ j, if (U i).phase.χ = (U j).phase.χ then ‖overlap (U i) (U j)‖^2 else 0) / K

theorem overlapMass_ge_one (U : Fin K → State T) (hK : 0 < K) :
    1 ≤ overlapMass U := by
  unfold overlapMass
  rw [le_div_iff₀ (by positivity), one_mul]
  calc
    _ = ∑ _ : Fin K, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
        if (U i).phase.χ = (U j).phase.χ then ‖overlap (U i) (U j)‖^2 else 0)
        (fun _ _ => by split <;> positivity) (Finset.mem_univ i))
      simp [overlap_self]

theorem dual_origin (U : Fin K → State T) (hK : 0 < K) :
    dualMeasure U K {0} = ENNReal.ofReal (overlapMass U) := by
  have hp : 0 < (K:ℝ) := by positivity
  have he (i j : Fin K) : (pairMeasure (U i) (U j) K K) {0} =
      ENNReal.ofReal ((if (U i).phase.χ = (U j).phase.χ then ‖overlap (U i) (U j)‖^2 else 0)
        / (K:ℝ)) := by
    rw [pair_origin _ _ _ hp]
    split
    · congr 1
      field_simp
    · simp
  have hn (i j : Fin K) : 0 ≤ (if (U i).phase.χ = (U j).phase.χ then
      ‖overlap (U i) (U j)‖^2 else 0) / (K:ℝ) := by split <;> positivity
  simp only [dualMeasure, sum_apply, he, overlapMass, Finset.sum_div]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))]
  exact Finset.sum_congr rfl fun i _ =>
    (ENNReal.ofReal_sum_of_nonneg (fun j _ => hn i j)).symm

theorem origin_identities (U : Fin K → State T) (hK : 0 < K) :
    directMeasure U K {0} = 1 ∧ dualMeasure U K {0} = ENNReal.ofReal (overlapMass U) ∧
      1 ≤ dualMeasure U K {0} := by
  refine ⟨direct_origin U hK (by positivity), dual_origin U hK, ?_⟩
  rw [dual_origin U hK,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (overlapMass_ge_one U hK)

end Vortex
