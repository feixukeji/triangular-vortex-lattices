import ExactCertificates.TaylorSynthesis
import ExactCertificates.FarTarget

/-!
# The target terms in the compact sign tests

The exponential is Taylor expanded once per panel. The three possible
rational numerators, the quadratic margin and the tenth Laguerre
polynomial are then multiplied exactly, with all high powers retained.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Bounds Set Real
namespace Compact

set_option maxRecDepth 3200
set_option maxHeartbeats 950000

def sigmaB (D : RB) : RB := piR.mul ((D.mul betaInvB).sub hB)

theorem sigma_mem {D : RB} {d : ℝ} (hd : D.Mem d) : (sigmaB D).Mem (sigma d) := by
  change (sigmaB D).Mem (π * (d/Spectrum.beta - Spectrum.h))
  rw [div_eq_mul_inv]
  exact RB.mem_mul mem_piR (RB.mem_sub (RB.mem_mul hd betaInv_mem) h_mem)

def dampedBoxes (D : RB) (i : Panel) : Boxes :=
  taylorBoxes (order i) (fun j => (powR D.neg j).mul (rbexp (D.neg.mul (centerB i))))
    ((powR D (order i)).mul (rbexp (D.neg.mul (leftB i))))

theorem damped_model {D : RB} {d : ℝ} (hd : D.Mem d) (hd' : 0 ≤ d)
    {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (fun u => Real.exp (-d*u)) (center i) t (order i) (dampedBoxes D i) := by
  refine taylor (order_ge i) (by fun_prop) ?_
    (RB.mem_mul (powR_mem hd (order i)) (mem_rbexp (RB.mem_mul (RB.mem_neg hd) (left_mem i)))) ?_
  · intro j _
    rw [iteratedDeriv_exp_const_mul]
    exact RB.mem_mul (powR_mem (RB.mem_neg hd) _)
      (mem_rbexp (RB.mem_mul (RB.mem_neg hd) (center_mem i)))
  · intro u hu
    rw [iteratedDeriv_exp_const_mul,abs_mul,abs_pow,abs_neg,abs_of_nonneg hd',
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (segment ht hu).1 (neg_nonpos.mpr hd'))) (by positivity)

theorem horner_eq (p : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    Model.hornerPoly p n x = ∑ j ∈ Finset.range (n+1), p (n-j) * x^j := by
  induction n with
  | zero => simp [Model.hornerPoly]
  | succ n ih =>
    change p (n+1) + x * Model.hornerPoly p n x = _
    rw [ih,Finset.sum_range_succ' (n := n+1),Nat.sub_zero,pow_zero,mul_one,
      add_comm (p (n+1)), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.succ_sub_succ_eq_sub,pow_succ]
    ring

noncomputable def lagCoeff (j : ℕ) :=
  let k := 10-j
  ((10:ℕ).choose k : ℝ) * (-(2*π/Spectrum.beta))^k / k.factorial

def lagCoeffB (j : ℕ) :=
  let k := 10-j
  ((powR (((piR.mulInt 2).mul betaInvB).neg) k).mulInt ((10:ℕ).choose k)).divNat k.factorial

theorem lagCoeff_mem (j : ℕ) : (lagCoeffB j).Mem (lagCoeff j) := by
  have he : ((piR.mulInt 2).mul betaInvB).neg.Mem (-(2*π/Spectrum.beta)) := by
    rw [div_eq_mul_inv]
    exact RB.mem_neg (RB.mem_mul (by simpa using RB.mem_mulInt 2 mem_piR) betaInv_mem)
  have hh := RB.mem_mulInt (((10:ℕ).choose (10-j)):ℤ) (powR_mem he (10-j))
  rw [Int.cast_natCast] at hh
  exact RB.mem_divNat (Nat.factorial_pos _) hh

theorem lag_eq : Model.hornerPoly lagCoeff 10 = Far.lag := by
  funext u
  rw [horner_eq,Far.lag,Vortex.laguerre]
  apply Finset.sum_congr rfl
  intro j hj
  have h : 10-(10-j) = j := by have := Finset.mem_range.mp hj; omega
  simp only [lagCoeff,h,show -(2*π*u/Vortex.beta) = -(2*π/Spectrum.beta)*u by
    change -(2*π*u/Spectrum.beta) = _; ring,mul_pow]
  ring

theorem lag_model {i : Panel} {t : ℝ} {F : ℝ → ℝ} {a : Boxes}
    (ha : Model F (center i) t (order i) a) :
    Model (fun u => Far.lag u * F u) (center i) t (order i + 10)
      (Model.hornerBoxes lagCoeffB (centerB i) a (order i) 10) := by
  rw [← lag_eq]
  exact ha.polynomial_mul (le_trans (by decide) (order_ge i)) (center_mem i)
    10 (fun j _ => lagCoeff_mem j)

def numeratorCoeff (k : Profile) (j : ℕ) : ℤ :=
  match k with
  | .plus => if j = 1 then -2 else 1
  | .upper => if j = 0 then 0 else if j = 1 then -1 else 1
  | .minus | .lower => if j = 1 then 1 else 0

noncomputable def numerator (k : Profile) (t : ℝ) : ℝ :=
  match k with
  | .plus => (t-1)^2
  | .upper => 1-t
  | .minus | .lower => t

theorem numerator_eq (k : Profile) :
    Model.hornerPoly (fun j => (numeratorCoeff k j:ℝ)) 2 = numerator k := by
  funext u
  cases k <;> norm_num [Model.hornerPoly,numerator,numeratorCoeff] <;> ring

def numeratorBoxes (k : Profile) (i : Panel) (a : Boxes) : Boxes :=
  Model.hornerBoxes (fun j => RB.ofInt (numeratorCoeff k j)) (centerB i) a (order i) 2

theorem numerator_model (k : Profile) {i : Panel} {t : ℝ} {F : ℝ → ℝ} {a : Boxes}
    (ha : Model F (center i) t (order i) a) :
    Model (fun u => numerator k u * F u) (center i) t (order i+2) (numeratorBoxes k i a) := by
  rw [← numerator_eq]
  exact ha.polynomial_mul (le_trans (by decide) (order_ge i)) (center_mem i)
    2 (fun j _ => RB.mem_ofInt _)

def marginCoeff (n : ℤ) (j : ℕ) : ℤ := if j = 0 then 1 else if j = 1 then -2*n else n^2

def marginBoxes (i : Panel) : Boxes :=
  Model.hornerBoxes (fun j => RB.ofInt (marginCoeff (anchor i) j)) (centerB i)
    (fun j => if j = 0 then RB.ofFrac (-1) (10^6) else RB.zero) (order i) 2

theorem margin_model (i : Panel) (t : ℝ) :
    Model (fun u => -(1/10^6)*(u-anchor i)^2) (center i) t (order i+2) (marginBoxes i) := by
  have he : (fun u : ℝ => -(1/10^6)*(u-anchor i)^2) =
      fun u => Model.hornerPoly (fun j => (marginCoeff (anchor i) j:ℝ)) 2 u * (-(1/10^6)) := by
    funext u
    norm_num [Model.hornerPoly,marginCoeff]
    ring
  have hb : (RB.ofFrac (-1) (10^6)).Mem (-(1/10^6)) := by
    have hh := RB.mem_ofFrac (-1) (q := 10^6) (by positivity)
    rw [Int.cast_neg,Int.cast_one,Nat.cast_pow,Nat.cast_ofNat,neg_div] at hh
    exact hh
  rw [he]
  exact (Model.constant hb).polynomial_mul (le_trans (by decide) (order_ge i)) (center_mem i)
    2 (fun j _ => RB.mem_ofInt _)

noncomputable def base (d a c ell t : ℝ) :=
  a * Real.exp (-sigma d*t) * (c - ell*Far.lag t)

noncomputable def adjusted (i : Panel) (q : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  q j t - 1/10^6 * (t-anchor i)^2

end Compact
end
end TriangularVortexLattices.ExactCertificates
