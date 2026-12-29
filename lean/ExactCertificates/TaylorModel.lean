import SQ.Num.FixSound
import ExactCertificates.Lift

/-!
# Certified real Taylor polynomials on the compact part

A model of order m encloses the Taylor coefficients through degree m−1
and the Lagrange error coefficient at m. The latter can depend on the
evaluation point. We keep the exact value and first derivative at the
center to support deleting the first two coefficients at a double zero.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open SQC Set
namespace Compact

abbrev Boxes := ℕ → RB

def Model (F : ℝ → ℝ) (x t : ℝ) (m : ℕ) (a : Boxes) :=
  DifferentiableAt ℝ F x ∧ ∃ c : ℕ → ℝ,
    (∀ j ≤ m, (a j).Mem (c j)) ∧ c 0 = F x ∧ c 1 = deriv F x ∧
      F t = ∑ j ∈ Finset.range (m+1), c j * (t-x)^j

/-- The final box encloses the signed derivative over the whole segment. -/
def taylorBoxes (m : ℕ) (d : Boxes) (M : RB) (k : ℕ) : RB :=
  (if k = m then RB.mk 0 M.absHi else d k).divNat k.factorial

variable {x t : ℝ} {m : ℕ} {F : ℝ → ℝ} {D : Boxes} {M : RB}

private lemma taylor_exact (hm : 1 ≤ m) (hs : ContDiff ℝ m F) :
    ∃ u ∈ uIcc x t,
      F t = (∑ j ∈ Finset.range m, iteratedDeriv j F x / j.factorial * (t-x)^j) +
        iteratedDeriv m F u / m.factorial * (t-x)^m := by
  cases m with
  | zero => omega
  | succ n =>
    rcases eq_or_ne x t with rfl|hx
    · refine ⟨x,left_mem_uIcc,?_⟩
      rw [Finset.sum_range_succ']
      simp
    obtain ⟨u,hu,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hs.contDiffOn
    refine ⟨u, Ioo_subset_Icc_self hu, ?_⟩
    rw [taylor_within_apply] at he
    have hj (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
        ((j.factorial : ℝ)⁻¹ * (t-x)^j) • iteratedDerivWithin j F (uIcc x t) x =
        iteratedDeriv j F x / j.factorial * (t-x)^j := by
      have h : ContDiffAt ℝ j F x :=
        (hs.of_le (by exact_mod_cast (Finset.mem_range.mp hj).le)).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx) h left_mem_uIcc,
        smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hj] at he
    rw [← div_mul_eq_mul_div] at he
    exact (sub_eq_iff_eq_add'.mp he)

theorem taylor (hm : 2 ≤ m) (hs : ContDiff ℝ m F)
    (hd : ∀ j < m, (D j).Mem (iteratedDeriv j F x))
    {B : ℝ} (hb : M.Mem B) (hc : ∀ u ∈ uIcc x t, |iteratedDeriv m F u| ≤ B) :
    Model F x t m (taylorBoxes m D M) := by
  obtain ⟨u,hu,he⟩ := taylor_exact (x := x) (t := t) (by omega : 1 ≤ m) hs
  let c (j : ℕ) := (if j = m then iteratedDeriv j F u else iteratedDeriv j F x) / j.factorial
  refine ⟨hs.differentiable (by exact_mod_cast (show m ≠ 0 by omega)) x,c,?_,?_,?_,?_⟩
  · intro j hj
    apply RB.mem_divNat (Nat.factorial_pos j)
    split
    next h =>
      subst j
      simp only [RB.Mem,Int.cast_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^128)]
      exact (mul_le_mul_of_nonneg_right ((hc u hu).trans (le_abs_self B)) (by positivity)).trans
        (RB.abs_le_absHi hb)
    next h => exact hd _ (by omega)
  · simp [c,show 0 ≠ m by omega]
  · simp [c,show 1 ≠ m by omega]
  · rw [Finset.sum_range_succ,he]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [c,(Finset.mem_range.mp hj).ne]
    · simp [c]

namespace Model

variable {G : ℝ → ℝ} {a b : Boxes}

theorem add (ha : Model F x t m a) (hb : Model G x t m b) :
    Model (F+G) x t m (fun j => (a j).add (b j)) := by
  obtain ⟨hF,c,hc,hc₀,hc₁,he⟩ := ha
  obtain ⟨hG,d,hd,hd₀,hd₁,hf⟩ := hb
  refine ⟨hF.add hG, fun j => c j + d j, fun j hj => RB.mem_add (hc j hj) (hd j hj),
    by simp [hc₀,hd₀], by simp [hc₁,hd₁,deriv_add hF hG], ?_⟩
  simp only [Pi.add_apply,he,hf,add_mul,Finset.sum_add_distrib]

theorem scale {r : ℝ} {R : RB} (ha : Model F x t m a) (hr : R.Mem r) :
    Model (fun u => r*F u) x t m (fun j => R.mul (a j)) := by
  obtain ⟨hF,c,hc,hc₀,hc₁,he⟩ := ha
  refine ⟨hF.const_mul _,fun j => r*c j,fun j hj => RB.mem_mul hr (hc j hj),
    by simp [hc₀],by simp only [hc₁,(hF.hasDerivAt.const_mul r).deriv],?_⟩
  simp only [he,Finset.mul_sum,mul_assoc]

theorem pad (hm : 1 ≤ m) (ha : Model F x t m a) :
    Model F x t (m+1) (fun j => if j ≤ m then a j else RB.zero) := by
  obtain ⟨hF,c,hc,hc₀,hc₁,he⟩ := ha
  refine ⟨hF,fun j => if j ≤ m then c j else 0, ?_,by simp [hc₀],by simp [hm,hc₁],?_⟩
  · intro j _
    dsimp only
    split
    · exact hc _ ‹_›
    · exact RB.mem_zero
  · rw [Finset.sum_range_succ,he]
    simp only [Nat.not_succ_le_self,ite_false,zero_mul,add_zero]
    exact Finset.sum_congr rfl fun j hj => by simp [Nat.le_of_lt_succ (Finset.mem_range.mp hj)]

/-- Multiplying by the centered variable has no truncation cost. -/
theorem shift (ha : Model F x t m a) :
    Model (fun u => (u-x)*F u) x t (m+1) (fun j => if j = 0 then RB.zero else a (j-1)) := by
  obtain ⟨hF,c,hc,hc₀,_,he⟩ := ha
  have hd := (hasDerivAt_id' x).sub_const x
  refine ⟨(hd.mul hF.hasDerivAt).differentiableAt,
    fun j => if j = 0 then 0 else c (j-1),?_,by simp,?_,?_⟩
  · intro j hj
    dsimp only
    split
    · exact RB.mem_zero
    · exact hc _ (by omega)
  · simpa [hc₀] using! (hd.mul hF.hasDerivAt).deriv.symm
  · dsimp only
    rw [Finset.sum_range_succ',he, Finset.mul_sum]
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_true,zero_mul,add_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring

theorem constant {r : ℝ} {R : RB} (hr : R.Mem r) :
    Model (fun _ => r) x t m (fun j => if j = 0 then R else RB.zero) := by
  refine ⟨differentiableAt_const _,fun j => if j = 0 then r else 0,?_,by simp,by simp,?_⟩
  · intro j _
    dsimp only
    split
    · exact hr
    · exact RB.mem_zero
  · simp [ite_mul]

def mulX (x : RB) (m : ℕ) (a : Boxes) (j : ℕ) : RB :=
  (if j = 0 then RB.zero else a (j-1)).add (x.mul (if j ≤ m then a j else RB.zero))

theorem variable_mul {X : RB} (hm : 1 ≤ m) (ha : Model F x t m a) (hx : X.Mem x) :
    Model (fun u => u*F u) x t (m+1) (mulX X m a) := by
  have he : (fun u => (u-x)*F u) + (fun u => x*F u) = fun u => u*F u := by
    funext u
    rw [Pi.add_apply]
    ring
  rw [← he]
  exact ha.shift.add ((ha.pad hm).scale hx)

/-- Exact multiplication by a polynomial using Horner's recursion. -/
def hornerPoly (p : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => p 0
  | n+1 => fun u => p (n+1) + u * hornerPoly p n u

def hornerBoxes (P : Boxes) (X : RB) (a : Boxes) (m : ℕ) : ℕ → Boxes
  | 0 => fun j => (P 0).mul (a j)
  | n+1 => fun j => ((P (n+1)).mul (if j ≤ m then a j else RB.zero)).add
      (mulX X (m+n) (hornerBoxes P X a m n) j)

theorem pad_to (hm : 1 ≤ m) (ha : Model F x t m a) (n : ℕ) :
    Model F x t (m+n) (fun j => if j ≤ m then a j else RB.zero) := by
  obtain ⟨hF,c,hc,hc₀,hc₁,he⟩ := ha
  refine ⟨hF,fun j => if j ≤ m then c j else 0, ?_,by simp [hc₀],by simp [hm,hc₁],?_⟩
  · intro j _
    dsimp only
    split
    · exact hc _ ‹_›
    · exact RB.mem_zero
  · rw [he]
    refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (by omega : m+1 ≤ m+n+1)) ?_)
    · exact Finset.sum_congr rfl fun j hj => by simp [Nat.le_of_lt_succ (Finset.mem_range.mp hj)]
    · intro j _ hj
      simp only [Finset.mem_range] at hj
      simp [show ¬j ≤ m by omega]

theorem polynomial_mul {X : RB} {P : Boxes} {p : ℕ → ℝ} (hm : 1 ≤ m)
    (ha : Model F x t m a) (hx : X.Mem x) (n : ℕ) (hp : ∀ i ≤ n, (P i).Mem (p i)) :
    Model (fun u => hornerPoly p n u * F u) x t (m+n) (hornerBoxes P X a m n) := by
  induction n with
  | zero => exact ha.scale (hp 0 le_rfl)
  | succ n ih =>
    have h := (ih (fun i hi => hp i (by omega))).variable_mul (by omega) hx
    have he : (fun u => hornerPoly p (n+1) u * F u) =
        (fun u => p (n+1) * F u) + (fun u => u * (hornerPoly p n u * F u)) := by
      funext u
      rw [hornerPoly,Pi.add_apply]
      ring
    rw [he]
    exact ((ha.pad_to hm (n+1)).scale (hp _ le_rfl)).add h

end Model
end Compact
end
end TriangularVortexLattices.ExactCertificates
