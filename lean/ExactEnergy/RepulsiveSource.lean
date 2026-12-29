import ExactEnergy.RepulsiveVectors

/-!
# Recovery of the physical targets and prescribed free entries

The mixed rational representation is used on all of ℝ, so its slope
at a node agrees with that of the normalized physical expression.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive
namespace Rows
open Elimination

variable {z σ d a t : ℝ}

theorem source_formula (k : Profile) (d a t : ℝ) (hz : 0 < z) :
    source k d a z t = a * Real.exp (-sigma d*t) * (average k z (c k) -
      laguerreAt k z * Far.lag t + Compact.numerator k t / D (s z) t) := by
  have he : D (s z) t = (t+z)/(1+z) := by
    unfold TriangularVortexLattices.ExactCertificates.D s
    field_simp
    ring
  simp only [source,Compact.mixed,base,Compact.base,average_smul,average_sub,average_right,
    average_ell,r,he,div_div_eq_mul_div]
  ring

theorem source_scalar (hz : 0 < z) :
    source .minus 1 1 z = Far.singleTarget (U (s z)) 0 ∧
    source .plus 1 1 z = Far.singleTarget (W (s z)) (laguerreAt .plus z) := by
  constructor <;> funext t <;>
    simp only [source_formula _ _ _ _ hz,average_c _ hz,Compact.numerator,laguerreAt_minus,
      Far.singleTarget,target,U,W] <;> ring

theorem source_upper (d a : ℝ) (hz : 0 < z) :
    source .upper d a z = target d a (TPlus (s z)) := by
  funext t
  have hl : laguerreAt .upper z = 0 := by simp [laguerreAt,minusRow_zero]
  rw [source_formula _ _ _ _ hz,average_c _ hz,hl]
  simp [Compact.numerator,target,TPlus]

theorem source_lower (d a : ℝ) (hz : 0 < z) :
    source .lower d a z = target d a (TMinus (s z)) := by
  funext t
  have hl : laguerreAt .lower z = 0 := by simp [laguerreAt,minusRow_zero]
  rw [source_formula _ _ _ _ hz,average_c _ hz,hl]
  simp [Compact.numerator,target,TMinus,U]

theorem scalar_free (k : Profile) (hk : k = .minus ∨ k = .plus) (d σ : ℝ) (hz : 0 < z) :
    meanFree k z (free k d σ) =
      scalarFree (average k z (entryAt k 0)) (average k z (entryAt k 1))
        (average k z (entryAt k 2)) := by
  rcases hk with rfl|rfl <;>
    simp only [meanFree,free,scalarFree,average_const _ hz.le]

theorem upper_free (d σ : ℝ) (hz : 0 < z) :
    meanFree .upper z (free .upper d σ) = repulsiveFree σ 1 := by
  simp only [meanFree,free,repulsiveFree,average_const _ hz.le]

theorem lower_free (d σ : ℝ) (hz : 0 < z) :
    meanFree .lower z (free .lower d σ) = repulsiveFree σ (1-20*s z/(21*sigma d)) := by
  simp only [meanFree,free,repulsiveFree,average_right,average_sub,average_div,average_smul,
    average_const _ hz.le,sRow,average_power _ (show 1 ≤ 3 by decide) hz,pow_one]

lemma source_nodes (k : Profile) (d a : ℝ) (hz : 0 < z) :
    AtPositiveNodes (source k d a z) := by
  intro n hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn.1
  have h₁ : ContDiffAt ℝ 2 (fun t => average k z (fun i => base k d a i t)) n :=
    ContDiffAt.sum (fun i _ => contDiffAt_const.mul (base_nodes k d a i n hn))
  have h₂ : ContDiffAt ℝ 2 (fun t => (1+z)/(t+z)) n :=
    contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) (show (n:ℝ)+z ≠ 0 by positivity)
  exact h₁.add (h₂.mul (r_smooth _ _ _).contDiffAt)

def solved (I : FiniteInverse σ) (k : Profile) (d a z : ℝ) :=
  residual I (source k d a z) ((meanFree k z (free k d σ)).wave σ)

theorem mean_correction (I : FiniteInverse σ) (k : Profile) (d a t : ℝ) (hz : 0 < z) :
    average k z (fun i => correction I k d a i t) =
      approximation I (source k d a z) ((meanFree k z (free k d σ)).wave σ) t := by
  simp only [correction,Pi.add_apply,average_add,← meanFree_wave,← meanCoeff_wave,
    ← finiteSolution_eq I k d a hz]
  rfl

theorem mixed_eq (I : FiniteInverse σ) (k : Profile) (d a : ℝ) (hz : 0 < z) :
    Compact.mixed k (q I k d a) (r k d a) z = solved I k d a z := by
  funext t
  simp only [Compact.mixed,q,average_add,mean_correction I k d a t hz,
    solved,residual,Pi.add_apply,source,Compact.mixed]
  ring

theorem mixed_direct (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1) (k : Profile)
    (d a : ℝ) (hz : 0 < z) :
    Compact.mixed k (bilateralQ Im Ip k d a) (r k d a) z =
      half 1 (solved Im k d a z) (solved Ip k d a z) := by
  funext t
  simp only [Compact.mixed,bilateralQ,half,average_add,average_smul,
    mean_correction Im k d a t hz,mean_correction Ip k d a t hz,solved,residual,Pi.add_apply,
    source,Compact.mixed]
  ring

theorem mixed_dual (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1) (k : Profile)
    (d a : ℝ) (hz : 0 < z) :
    Compact.mixed k (dualQ Im Ip k d a) 0 z =
      half (-1) (solved Im k d a z) (solved Ip k d a z) := by
  funext t
  simp only [Compact.mixed,dualQ,half,average_add,average_smul,
    mean_correction Im k d a t hz,mean_correction Ip k d a t hz,
    solved,residual,Pi.add_apply,Pi.zero_apply]
  ring

end Rows
end Vortex.Repulsive
end
