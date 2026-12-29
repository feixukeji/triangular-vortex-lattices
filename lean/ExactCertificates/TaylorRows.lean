import ExactCertificates.TaylorColumns
import ExactEnergy.RepulsiveVectors

/-!
# Executable compact tests for the actual parameter rows

The same signed solution tables are used for both bilateral residuals.
No Taylor boxes are supplied as analytic hypotheses.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Set Elimination Vortex.Repulsive Interpolation
namespace Compact
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000

structure TargetData where
  D : RB
  A : RB
  C : ℕ → RB
  L : ℕ → RB
  ratio : ℕ → RB

structure TargetData.Valid (B : TargetData) (k : Profile) (d a : ℝ) : Prop where
  scale : B.D.Mem d
  decay : 0 ≤ sigma d
  amplitude : B.A.Mem a
  constant : ∀ j ≤ degreeBound k, (B.C j).Mem (Rows.c k j)
  laguerre : ∀ j ≤ degreeBound k, (B.L j).Mem (Rows.ell k j)
  weight : ∀ j < degreeBound k, (B.ratio j).Mem (fraction k j)

structure SolutionData where
  free : ℕ → FreeBoxes
  X : ℕ → FinIndex → RB

structure SolutionData.Valid (B : SolutionData) {σ : ℝ} (I : FiniteInverse σ)
    (k : Profile) (d a : ℝ) : Prop where
  amplitude : ∀ j ≤ degreeBound k, (B.free j).Mem (Rows.free k d σ j)
  coefficient : ∀ j ≤ degreeBound k, ∀ m, (B.X j m).Mem (Rows.x I k d a j m)

def SolutionData.fourier (B : SolutionData) (s : ℤ) (i : Panel) (j : ℕ) :=
  signedRowB (RB.ofInt s) (B.free j) (B.X j) i

def bilateral (M P : SolutionData) (s : ℤ) (i : Panel) (j : ℕ) :=
  halfBoxes (RB.ofInt s) (M.fourier (-1) i j) (P.fourier 1 i j)

def cancelFirst : Profile → Bool
  | .minus | .lower => true
  | .plus | .upper => false

def rowCount : Profile → ℕ
  | .plus => 82
  | .minus => 81
  | .upper | .lower => 77

theorem rowCount_eq (k : Profile) : rowCount k = degreeBound k := by
  obtain ⟨hp,hm,hu,hl⟩ := degreeBound_values
  cases k <;> simp [rowCount,hp,hm,hu,hl]

def checkTarget (k : Profile) (B : TargetData) (Y : Panel → ℕ → Boxes) (i : Panel) :=
  checkPanel (rowCount k) (cancelFirst k) i (assembled (rowCount k) B.ratio
    (qBoxes B.D B.A B.C B.L Y) (rBoxes k B.D B.A) i)

def checkDual (k : Profile) (B : TargetData) (M P : SolutionData) (i : Panel) :=
  checkPanel (rowCount k) true i (assembled (rowCount k) B.ratio
    (fun i j => pad (order i) (bilateral M P (-1) i j)) (fun _ => zeroBoxes) i)

variable {k : Profile} {d a σ : ℝ} {B : TargetData} {M P : SolutionData}
  {Im : FiniteInverse (-1)} {Ip : FiniteInverse 1}

theorem SolutionData.Valid.model {I : FiniteInverse σ} (h : M.Valid I k d a)
    {s : ℤ} (hs : (s:ℝ) = σ) (i : Panel) (j : ℕ) (hj : j ≤ degreeBound k)
    (t : ℝ) (ht : t ∈ Icc (left i) (right i)) :
    Model (Rows.correction I k d a j) (center i) t (order i) (M.fourier s i j) :=
  signedRow_model (hs ▸ RB.mem_ofInt s) (h.amplitude j hj) (h.coefficient j hj) ht

theorem TargetData.Valid.checked (h : B.Valid k d a)
    {Y : Panel → ℕ → Boxes} {y : ℕ → ℝ → ℝ}
    (hy : ∀ i j, j ≤ degreeBound k → ∀ t ∈ Icc (left i) (right i),
      Model (y j) (center i) t (order i) (Y i j))
    (hc : ∀ i, checkTarget k B Y i) :
    Checked k (fun j => Rows.base k d a j + y j) (Rows.r k d a) := by
  simp only [checkTarget,rowCount_eq] at hc
  exact checked_target h.weight h.scale h.decay h.amplitude h.constant h.laguerre hy
    (by cases k <;> simp [cancelFirst,numerator]) hc

theorem checked_scalar_rows (h : B.Valid k d a) (hm : M.Valid Im k d a)
    (hc : ∀ i, checkTarget k B (M.fourier (-1)) i) :
    Checked k (Rows.q Im k d a) (Rows.r k d a) :=
  h.checked (hm.model (s := -1) (by norm_num)) hc

theorem checked_bilateral_rows (h : B.Valid k d a)
    (hm : M.Valid Im k d a) (hp : P.Valid Ip k d a)
    (hc : ∀ i, checkTarget k B (bilateral M P 1) i) (hc' : ∀ i, checkDual k B M P i) :
    Checked k (Rows.bilateralQ Im Ip k d a) (Rows.r k d a) ∧
    Checked k (Rows.dualQ Im Ip k d a) 0 := by
  have he (s : ℤ) (i : Panel) (j : ℕ) (hj : j ≤ degreeBound k)
      (t : ℝ) (ht : t ∈ Icc (left i) (right i)) :=
    half_model (RB.mem_ofInt s) (hm.model (s := -1) (by norm_num) i j hj t ht)
      (hp.model (s := 1) (by norm_num) i j hj t ht)
  have he₁ := he 1
  have he₂ := he (-1)
  simp only [Int.cast_one,Int.cast_neg] at he₁ he₂
  simp only [checkDual,rowCount_eq] at hc'
  exact ⟨h.checked he₁ hc,checked_dual h.weight he₂ hc'⟩

end Compact
end
end TriangularVortexLattices.ExactCertificates
