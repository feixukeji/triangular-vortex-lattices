import ExactCertificates.PeriodicJets
import Mathlib.Analysis.Normed.Lp.lpSpace
import Vortex.Schur

/-!
# The actual finite block and the column-sum operator construction

The two coordinates at a node use false for the value (double pole)
and true for the derivative (simple pole). All matrix and sequence
norms below are ℓ¹ norms, with the two entries counted separately.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
namespace Interpolation

open Pole

abbrev FinIndex := (↥finiteNodes) × Bool
abbrev TailIndex := (↥tailNodes) × Bool
abbrev Coeff (ι : Type) := lp (fun _ : ι => ℝ) 1

def order (b : Bool) : Pole.Order := if b then .simple else .double

def project (x : ℝ × ℝ) (b : Bool) : ℝ := if b then x.2 else x.1

def direct (n : ℤ) (b : Bool) : ℝ → ℝ :=
  if n ∈ coreNodes then periodicDirect (order b) n else poleColumn (order b) n

def dual (n : ℤ) (b : Bool) : ℝ → ℝ :=
  if n ∈ coreNodes then periodicDual (order b) n else poleDual (order b) n

def column (σ : ℝ) (n : ℤ) (b : Bool) := signed σ (direct n b) (dual n b)

def coordinate (f : ℝ → ℝ) (m : ℤ) (b : Bool) := project (profileJet f m) b

/-- Row i of column j includes all direct aliases and the signed transform. -/
def entry (σ : ℝ) (i j : FinIndex) : ℝ := coordinate (column σ j.1 j.2) i.1 i.2

variable {ι κ : Type}

theorem coeff_norm (x : Coeff ι) : HasSum (fun i => |x i|) ‖x‖ := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    lp.hasSum_norm (by simp) x

theorem coeff_finite_norm [Fintype ι] (x : Coeff ι) : ‖x‖ = ∑ i, |x i| :=
  (coeff_norm x).unique (hasSum_fintype _)

theorem coeff_mem {x : ι → ℝ} (h : Summable (fun i => |x i|)) : Memℓp x 1 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {v : ι → F} {K : ℝ}

theorem scale_columns (hv : ∀ i, ‖v i‖ ≤ K) (x : Coeff ι) :
    Summable (fun i => x i • v i) ∧ ‖∑' i, x i • v i‖ ≤ K * ‖x‖ := by
  have hs := (coeff_norm x).mul_left K
  have hb (i : ι) : ‖x i • v i‖ ≤ K * |x i| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)
  have h₁ := hs.summable.of_nonneg_of_le (fun i => norm_nonneg _) hb
  exact ⟨h₁.of_norm, (norm_tsum_le_tsum_norm h₁).trans (hasSum_le hb h₁.hasSum hs)⟩

/-- Every uniformly bounded family of columns gives a continuous map on ℓ¹. -/
def fromColumns (v : ι → F) {K : ℝ} (hv : ∀ i, ‖v i‖ ≤ K) : Coeff ι →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun x := ∑' i, x i • v i
      map_add' x y := by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (scale_columns hv x).1.tsum_add (scale_columns hv y).1
      map_smul' c x := by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
        exact (scale_columns hv x).1.tsum_const_smul c }
    K (fun x => (scale_columns hv x).2)

theorem columns_norm (hK : 0 ≤ K) (hv : ∀ i, ‖v i‖ ≤ K) :
    ‖fromColumns v hv‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound _ hK (fun x => (scale_columns hv x).2)

theorem columns_apply {v : ι → Coeff κ} (hv : ∀ i, ‖v i‖ ≤ K) (x : Coeff ι) (j : κ) :
    HasSum (fun i => v i j * x i) (fromColumns v hv x j) := by
  have h := (scale_columns hv x).1.hasSum.mapL (lp.evalCLM ℝ (fun _ : κ => ℝ) 1 j)
  change HasSum (fun i => x i * v i j) (fromColumns v hv x j) at h
  simpa only [mul_comm] using h

private def finiteColumn (a : FinIndex → FinIndex → ℝ) (j : FinIndex) : Coeff FinIndex :=
  ⟨fun i => a i j, Memℓp.all _⟩

private theorem finite_bounded (a : FinIndex → FinIndex → ℝ) (j : FinIndex) :
    ‖finiteColumn a j‖ ≤ ∑ i, ‖finiteColumn a i‖ :=
  Finset.single_le_sum (f := fun i => ‖finiteColumn a i‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

def matrix (a : FinIndex → FinIndex → ℝ) : Coeff FinIndex →L[ℝ] Coeff FinIndex :=
  fromColumns (finiteColumn a) (finite_bounded a)

theorem matrix_apply (a : FinIndex → FinIndex → ℝ) (x : Coeff FinIndex) (i : FinIndex) :
    matrix a x i = ∑ j, a i j * x j :=
  (columns_apply (finite_bounded a) x i).unique (hasSum_fintype _)

theorem matrix_norm (a : FinIndex → FinIndex → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ j, (∑ i, |a i j|) ≤ K) : ‖matrix a‖ ≤ K := by
  have hb (j : FinIndex) : ‖finiteColumn a j‖ ≤ K := by
    rw [coeff_finite_norm]
    exact ha j
  exact columns_norm hK hb

def M (σ : ℝ) : Coeff FinIndex →L[ℝ] Coeff FinIndex := matrix (entry σ)

theorem M_apply (σ : ℝ) (x : Coeff FinIndex) (i : FinIndex) :
    M σ x i = ∑ j, entry σ i j * x j := matrix_apply _ _ _

end Interpolation
end
end TriangularVortexLattices.ExactCertificates
