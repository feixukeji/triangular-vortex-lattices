import ExactCertificates.TaylorRadial

/-!
# Recurrences for exact jets at every panel center

In the transformed case the factor of the highest derivative is the
center coordinate itself. At zero the equation gives the next derivative
directly, with leading coefficient k+1. The direct calculation uses one
extra derivative of the known numerator at a removable pole.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Spectrum Pole Vortex.Repulsive
open scoped Real
namespace Compact.Radial
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

def prior (k : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ := k * iteratedDeriv (k-1) f t

theorem jet_diff {f : ℝ → ℝ} (hf : ∀ m : ℕ, ContDiff ℝ m f) (k : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_nat_iff_iteratedDeriv.mp (hf (k+1))).2 k (by omega) t).hasDerivAt

theorem prior_diff {f : ℝ → ℝ} (hf : ∀ m : ℕ, ContDiff ℝ m f) (k : ℕ) (t : ℝ) :
    HasDerivAt (prior k f) (k * iteratedDeriv k f t) t := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    have he : prior 0 f = fun _ => 0 := by funext x; simp [prior]
    rw [he]
    exact hasDerivAt_const t 0
  | succ k => exact (jet_diff hf k t).const_mul _

def directSource (j : Order) (n : ℤ) : ℝ → ℝ :=
  match j with
  | .simple => periodicProduct
  | .double => poleColumn .simple n

theorem directSource_smooth (j : Order) (n : ℤ) (k : ℕ) :
    ContDiff ℝ k (directSource j n) := by
  cases j
  · rw [directSource,← background_direct]
    exact backgroundBand.spectrum.normalized.smooth k
  · exact poleColumn_smooth _ _ k

theorem direct_equation (j : Order) {n : ℤ} (hn : n % 36 ∈ residues) (t : ℝ) :
    (t-n) * poleColumn j n t = directSource j n t := by
  cases j
  · rw [mul_comm,pole_simple hn,directSource]
  · by_cases ht : t = n
    · rw [ht,sub_self,zero_mul,directSource,(simple_center hn).1]
    apply mul_right_cancel₀ (sub_ne_zero.mpr ht)
    rw [directSource,pole_simple hn,← pole_double hn]
    ring

theorem direct_jet (j : Order) {n : ℤ} (hn : n % 36 ∈ residues) (k : ℕ) (t : ℝ) :
    (t-n) * iteratedDeriv k (poleColumn j n) t + prior k (poleColumn j n) t =
      iteratedDeriv k (directSource j n) t := by
  induction k generalizing t with
  | zero => simp [prior,direct_equation j hn]
  | succ k ih =>
    have h := (((hasDerivAt_id' t).sub_const (n:ℝ)).mul
      (jet_diff (poleColumn_smooth j n) k t)).add (prior_diff (poleColumn_smooth j n) k t)
    have he := (h.congr_of_eventuallyEq (f₁ := iteratedDeriv k (directSource j n)) (Filter.Eventually.of_forall
      (fun y => (ih y).symm))).unique (jet_diff (directSource_smooth j n) k t)
    simp only [prior,Nat.succ_sub_one,Nat.cast_succ]
    linear_combination he

def inverseScale : ℝ := π^2*4/3
def middle (k : ℕ) (t : ℝ) := (k:ℝ)+1-2*shift*t
def bottom (k : ℕ) (n t : ℝ) := inverseScale*n + shift^2*t - (2*k+1)*shift

theorem scale_cancel : inverseScale * scale = 1 := by
  rw [inverseScale,scale,beta_sq]
  have := Real.pi_pos
  field_simp

theorem source_smooth (j : Order) (n : ℤ) (k : ℕ) : ContDiff ℝ k (source j n) := by
  cases j
  · exact background_smooth k
  · exact (poleBand .simple n).spectrum.dual.normalized.smooth k

theorem middle_deriv (k : ℕ) (t : ℝ) : HasDerivAt (middle k) (-(2*shift)) t := by
  exact (((hasDerivAt_id' t).const_mul (2*shift)).const_sub ((k:ℝ)+1)).congr_deriv (by ring)

theorem bottom_deriv (k : ℕ) (n t : ℝ) : HasDerivAt (bottom k n) (shift^2) t := by
  exact ((((hasDerivAt_id' t).const_mul (shift^2)).const_add (inverseScale*n)).sub_const
    ((2*(k:ℝ)+1)*shift)).congr_deriv (by ring)

theorem transformed_jet (j : Order) {n : ℤ} (hn : n % 36 ∈ residues) (k : ℕ) (t : ℝ) :
    t * iteratedDeriv (k+2) (poleDual j n) t +
    middle k t * iteratedDeriv (k+1) (poleDual j n) t +
    bottom k n t * iteratedDeriv k (poleDual j n) t +
    shift^2 * prior k (poleDual j n) t +
    inverseScale * iteratedDeriv k (source j n) t = 0 := by
  induction k generalizing t with
  | zero =>
    have he := congrArg (inverseScale * ·) (equation j hn t)
    simp only [factor₀,factor₁,factor₂,mul_add,mul_zero,← mul_assoc,scale_cancel,one_mul] at he
    simp only [middle,bottom,prior,Nat.cast_zero,iteratedDeriv_zero,zero_mul]
    rw [iteratedDeriv_zero] at he
    linear_combination he
  | succ k ih =>
    have hf : ∀ m : ℕ, ContDiff ℝ m (poleDual j n) :=
      fun m => (poleBand j n).spectrum.dual.normalized.smooth m
    have h := (((((hasDerivAt_id' t).mul (jet_diff hf (k+2) t)).add
      ((middle_deriv k t).mul (jet_diff hf (k+1) t))).add
      ((bottom_deriv k n t).mul (jet_diff hf k t))).add
      ((prior_diff hf k t).const_mul (shift^2))).add
      ((jet_diff (source_smooth j n) k t).const_mul inverseScale)
    have he := (h.congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ)) (Filter.Eventually.of_forall
      (fun y => (ih y).symm))).unique (hasDerivAt_const t 0)
    simp only [middle,bottom,prior,Nat.succ_sub_one,Nat.cast_succ] at he ⊢
    linear_combination he

end Compact.Radial
end
end TriangularVortexLattices.ExactCertificates
