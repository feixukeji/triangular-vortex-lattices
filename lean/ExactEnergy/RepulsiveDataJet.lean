import ExactEnergy.RepulsiveBracket
import ExactCertificates.TaylorInput

/-!
# Enclosures of the two derivatives used to build the right-hand sides

The same operations handle the free spectra and the polynomial target.
All products use differentiation on the underlying functions.
-/

section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive
namespace Rows
open Elimination SQC Bounds

variable {z σ d a t : ℝ}

open Compact

structure DataJet where
  v : RB
  slope : RB

namespace DataJet

structure Mem (B : DataJet) (f : ℝ → ℝ) (t : ℝ) : Prop where
  val : B.v.Mem (f t)
  der : B.slope.Mem (deriv f t)
  diff : DifferentiableAt ℝ f t

variable {A B : DataJet} {f g : ℝ → ℝ} {T R : RB}

def constant (A : RB) : DataJet := ⟨A,RB.zero⟩
def argument (T : RB) : DataJet := ⟨T,RB.ofInt 1⟩
def add (A B : DataJet) : DataJet := ⟨A.v.add B.v,A.slope.add B.slope⟩
def sub (A B : DataJet) : DataJet := ⟨A.v.sub B.v,A.slope.sub B.slope⟩
def scale (R : RB) (A : DataJet) : DataJet := ⟨R.mul A.v,R.mul A.slope⟩
def mul (A B : DataJet) : DataJet := ⟨A.v.mul B.v,(A.slope.mul B.v).add (A.v.mul B.slope)⟩
def exp (A : DataJet) : DataJet := ⟨rbexp A.v,(rbexp A.v).mul A.slope⟩
def fromDerivatives (u : ℕ → RB) : DataJet := ⟨u 0,u 1⟩

theorem constant_mem (h : R.Mem a) : (constant R).Mem (fun _ => a) t :=
  ⟨h,by rw [deriv_const]; exact RB.mem_zero,differentiableAt_const _⟩

theorem argument_mem (h : T.Mem t) : (argument T).Mem (fun u => u) t :=
  ⟨h,by rw [(hasDerivAt_id' _).deriv]; simpa only [argument,Int.cast_one] using RB.mem_ofInt 1,(hasDerivAt_id' _).differentiableAt⟩

theorem Mem.add (hf : A.Mem f t) (hg : B.Mem g t) : (A.add B).Mem (f+g) t :=
  ⟨RB.mem_add hf.val hg.val,by rw [deriv_add hf.diff hg.diff]; exact RB.mem_add hf.der hg.der,
    hf.diff.add hg.diff⟩

theorem Mem.sub (hf : A.Mem f t) (hg : B.Mem g t) : (A.sub B).Mem (f-g) t :=
  ⟨RB.mem_sub hf.val hg.val,by rw [deriv_sub hf.diff hg.diff]; exact RB.mem_sub hf.der hg.der,
    hf.diff.sub hg.diff⟩

theorem Mem.scale (hf : A.Mem f t) (h : R.Mem a) :
    (A.scale R).Mem (fun u => a*f u) t := by
  have hd := hf.diff.hasDerivAt.const_mul a
  exact ⟨RB.mem_mul h hf.val,by rw [hd.deriv]; exact RB.mem_mul h hf.der,hd.differentiableAt⟩

theorem Mem.mul (hf : A.Mem f t) (hg : B.Mem g t) : (A.mul B).Mem (f*g) t := by
  refine ⟨RB.mem_mul hf.val hg.val,?_,hf.diff.mul hg.diff⟩
  rw [deriv_mul hf.diff hg.diff]
  exact RB.mem_add (RB.mem_mul hf.der hg.val) (RB.mem_mul hf.val hg.der)

theorem Mem.exp (hf : A.Mem f t) : A.exp.Mem (fun u => Real.exp (f u)) t := by
  have hd := hf.diff.hasDerivAt.exp
  exact ⟨mem_rbexp hf.val,by rw [hd.deriv]; exact RB.mem_mul (mem_rbexp hf.val) hf.der,hd.differentiableAt⟩

theorem fromDerivatives_mem {u : ℕ → RB} (hf : ContDiff ℝ 1 f)
    (h : ∀ k, (u k).Mem (iteratedDeriv k f t)) : (fromDerivatives u).Mem f t := by
  have hv := h 0
  have hd := h 1
  rw [iteratedDeriv_zero] at hv
  rw [iteratedDeriv_one] at hd
  exact ⟨hv,hd,hf.differentiable (by simp) _⟩

def horner (p : ℕ → RB) (T : RB) : ℕ → DataJet
  | 0 => constant (p 0)
  | n+1 => (constant (p (n+1))).add ((argument T).mul (horner p T n))

theorem horner_mem {P : ℕ → RB} {p : ℕ → ℝ} (hp : ∀ j, (P j).Mem (p j))
    (ht : T.Mem t) (n : ℕ) : (horner P T n).Mem (Model.hornerPoly p n) t := by
  induction n with
  | zero => exact constant_mem (hp _)
  | succ n ih => exact (constant_mem (hp _)).add ((argument_mem ht).mul ih)

def gaussian (D A T : RB) : DataJet :=
  (((argument T).scale (sigmaB D).neg).exp).scale A

def targetBase (k : Profile) (D A T : RB) (i : ℕ) : DataJet :=
  (gaussian D A T).mul ((constant (constantB k i)).sub
    ((horner lagCoeffB T 10).scale (decimalB k 3 i)))

def targetR (k : Profile) (D A T : RB) : DataJet :=
  (horner (fun j => RB.ofInt (numeratorCoeff k j)) T 2).mul (gaussian D A T)

variable {D A₀ : RB} {k : Profile}

theorem gaussian_mem (hd : D.Mem d) (ha : A₀.Mem a) (ht : T.Mem t) :
    (gaussian D A₀ T).Mem (fun u => a * Real.exp (-sigma d*u)) t :=
  ((argument_mem ht).scale (RB.mem_neg (sigma_mem hd))).exp.scale ha

theorem targetBase_mem (hd : D.Mem d) (ha : A₀.Mem a) (ht : T.Mem t)
    {i : ℕ} (hi : i ≤ degreeBound k) : (targetBase k D A₀ T i).Mem (Rows.base k d a i) t := by
  have hl := horner_mem lagCoeff_mem ht 10
  rw [lag_eq] at hl
  exact (gaussian_mem hd ha ht).mul ((constant_mem (constantB_mem hi)).sub
    (hl.scale (decimalB_mem k 3 i)))

theorem targetR_mem (k : Profile) (hd : D.Mem d) (ha : A₀.Mem a) (ht : T.Mem t) :
    (targetR k D A₀ T).Mem (Rows.r k d a) t := by
  have hn := horner_mem (fun j => RB.mem_ofInt (numeratorCoeff k j)) ht 2
  rw [numerator_eq] at hn
  exact hn.mul (gaussian_mem hd ha ht)

end DataJet

end Rows
end Vortex.Repulsive
end
