import Vortex.Scaling
import ExactFourier.Conditions
import ExactFourier.Classification

/-!
# The bilateral energy identity at full coupling

Compute the direct integral using its actual atoms. Split the paired
integrals at zero and keep the excess overlap of equal-phase components.
-/
noncomputable section
open SQ SQ.Torus MeasureTheory Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open scoped Real Classical ENNReal
namespace Vortex

variable {T : Torus} {K : ℕ}

theorem overlapMass_eq_one (U : Fin K → State T) (hK : 0 < K) :
    overlapMass U = 1 ↔ SameOrthogonal U := by
  let f (i j : Fin K) := if (U i).phase.χ = (U j).phase.χ then
    ‖overlap (U i) (U j)‖^2 else 0
  let g (i j : Fin K) := f i j - if i = j then 1 else 0
  have hn (i j) : 0 ≤ g i j := by
    by_cases h : i = j
    · simp [g,f,h,overlap_self]
    · simp only [g,f,ite_eq_right h,sub_zero]
      split <;> positivity
  have he : (∑ i, ∑ j, g i j) = (∑ i, ∑ j, f i j) - (K:ℝ) := by
    simp [g,Finset.sum_sub_distrib]
  rw [overlapMass,div_eq_iff (by positivity),one_mul]
  change (∑ i, ∑ j, f i j) = (K:ℝ) ↔ _
  rw [← sub_eq_zero, ← he, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn _ j)]
  constructor
  · intro h i j hij hp
    simpa [g,f,hp,hij] using h i (Finset.mem_univ _) j (Finset.mem_univ _)
  · intro h i _ j _
    by_cases hij : i = j
    · simp [g,f,hij,overlap_self]
    by_cases hp : (U i).phase.χ = (U j).phase.χ
    · simp [g,f,hij,hp,h i j hij hp]
    simp [g,f,hij,hp]

theorem DirectShells.total {U : Fin K → State T} (h : DirectShells U) (hK : 0 < K) :
    TotalShells U := by
  intro k hk
  by_cases hz : k = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨n,_,hn⟩ := h k hz hk
  rw [← mul_div_assoc, div_eq_iff (by positivity), mul_comm (n:ℝ)] at hn
  exact ⟨n,hn⟩

theorem multiEnergy_integral (U : Fin K → State T) (hK : 0 < K)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Integrable (radialTest (fun x => w a b (K*x))) (directMeasure U K) ∧
    (∫ z, radialTest (fun x => w a b (K*x)) z ∂directMeasure U K) =
      multiEnergy a b 1 U / (K:ℝ)^2 := by
  have hk : (K:ℝ) ≠ 0 := by positivity
  have hs : Summable (fun k => w a b ((K:ℝ)*(sk T k / (K:ℝ))) * ‖totalAmp U k‖^2) := by
    simpa only [mul_div_cancel₀ _ hk] using summable_totalEnergy U ha b
  simpa [multiEnergy,multiPower,mul_div_cancel₀ _ hk] using
    direct_integral U (by positivity : (0:ℝ) < K) (fun x => w a b (K*x)) hs

theorem theta_bilateral (g : ℝ → ℝ) (R : RadialPair)
    (hz : ∀ x : ℝ, 0 < x → (∃ n ∈ shells, beta*x = (n:ℝ)) →
        g x - R.f x = 0 ∧ R.g x = 0) :
    theta triTorus g = g 0 - R.f 0 + R.g 0 := by
  obtain ⟨v⟩ := state_nonempty triTorus
  have hv := triangular_on_triTorus v
  have hp := diagonal_pairing v R
  rw [triangular_spectrum v hv,triangular_spectrum v hv] at hp
  let c := g 0 - R.f 0
  have h (k : Label) (hk : k ≠ 0) :=
    hz _ (sk_pos triTorus hk) (hv.support_shells hk (by rw [q_one_flux v triTorus_N]; exact one_pos))
  rw [theta, theta, tsum_eq_single 0 (fun k hk => (h k hk).2),sk_zero] at hp
  have hsum := (summable_radial_ak (T := triTorus) R.decay_f).hasSum
  change HasSum (fun k => R.f (sk triTorus k)) (∑' k, R.f (sk triTorus k)) at hsum
  rw [hp] at hsum
  rw [theta]
  apply HasSum.tsum_eq
  refine ((hasSum_ite_eq (α := ℝ) (β := Label) 0 c).add hsum).congr_fun fun k => ?_
  by_cases hk : k = 0
  · simp [hk,c]
  · simp [hk,sub_eq_zero.mp (h k hk).1]

def offOrigin (f : ℝ → ℝ) (μ : Measure ℂ) :=
  ∫ z in ({0} : Set ℂ)ᶜ, radialTest f z ∂μ

lemma split_origin {f : ℝ → ℝ} {μ : Measure ℂ} (h : Integrable (radialTest f) μ) :
    (∫ z, radialTest f z ∂μ) = μ.real {0} * f 0 + offOrigin f μ := by
  rw [← integral_add_compl (measurableSet_singleton 0) h, integral_singleton, smul_eq_mul]
  simp [offOrigin,radialTest]

/-- Equation (bilateral), for all integrable targets and every radial pair
whose two residuals vanish on positive triangular shells. -/
theorem bilateral (U : Fin K → State T) (hK : 0 < K) (g : ℝ → ℝ) (R : RadialPair)
    (hi : Integrable (radialTest g) (directMeasure U K))
    (hz : ∀ x : ℝ, 0 < x → (∃ n ∈ shells, beta*x = (n:ℝ)) →
        g x - R.f x = 0 ∧ R.g x = 0) :
    (∫ z, radialTest g z ∂directMeasure U K) - theta triTorus g =
      offOrigin (fun x => g x - R.f x) (directMeasure U K) +
      offOrigin R.g (dualMeasure U K) + R.g 0 * (overlapMass U - 1) := by
  obtain ⟨hf,hg,h⟩ := measures_pairing U (by positivity : (0:ℝ) < K) R
  have he := split_origin (f := fun x => g x - R.f x) (hi.sub hf)
  change (∫ z, radialTest g z - radialTest R.f z ∂directMeasure U K) = _ at he
  rw [integral_sub hi hf,h,split_origin hg,measureReal_def,measureReal_def,
    direct_origin U hK (by positivity),dual_origin U hK,ENNReal.toReal_one,
    ENNReal.toReal_ofReal (zero_le_one.trans (overlapMass_ge_one U hK))] at he
  rw [theta_bilateral g R hz]
  linarith only [he]

end Vortex
