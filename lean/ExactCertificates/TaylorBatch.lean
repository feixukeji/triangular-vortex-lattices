import ExactCertificates.TaylorDot
import ExactCertificates.HarmonicValues
import ExactCertificates.SeedValues
import ExactCertificates.TaylorInput
import ExactCertificates.TaylorEndpoints

/-!
# The compact tests with shared Fourier jets and packed products

A single initial table supplies the nonperiodic transformed columns.
Every sign and parameter row uses the same collection of panel centers.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Set Pole Vortex.Repulsive Interpolation
namespace Compact.Fast
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def basis : Basis := ⟨Radial.seed,Harmonics.fastBoxes⟩

theorem basis_valid (hh : Harmonics.fastBoxes = Harmonics.boxes) (h : ∀ j n, PoleIndex n → ∀ i k, k ≤ 1 →
    (Radial.seed j n i k).Mem (iteratedDeriv k (poleDual j n) (center i))) :
    basis.Valid := by
  unfold basis
  rw [hh]
  exact ⟨h,fun d j n _ _ ht => Harmonics.model d j n ht⟩

def scalar (B : TargetData) (M : Solutions) (k : Profile) (i : Panel) : Bool :=
  checkTarget k B (synthesize basis M (-1)) i

def paired (M P : Solutions) (s : ℤ) (i : Panel) (j : ℕ) :=
  halfBoxes (RB.ofInt s) (synthesize basis M (-1) i j) (synthesize basis P 1 i j)

def pair (B : TargetData) (M P : Solutions) (k : Profile) (i : Panel) : Bool :=
  checkTarget k B (paired M P 1) i &&
  checkPanel (rowCount k) true i (assembled (rowCount k) B.ratio
    (fun i j => pad (order i) (paired M P (-1) i j)) (fun _ => zeroBoxes) i)

def Solutions.ValidRows (M : Solutions) {σ : ℝ} (I : FiniteInverse σ)
    (k : Profile) (d a : ℝ) :=
  ∀ j ≤ degreeBound k, M.Valid j (Rows.free k d σ j) (Rows.x I k d a j)

variable {k : Profile} {d a σ : ℝ} {B : TargetData} {M P : Solutions}
  {Im : FiniteInverse (-1)} {Ip : FiniteInverse 1}

theorem Solutions.ValidRows.model (hb : basis.Valid) {I : FiniteInverse σ}
    (h : M.ValidRows I k d a) {s : ℤ} (hs : (s:ℝ) = σ)
    (i : Panel) (j : ℕ) (hj : j ≤ degreeBound k)
    (t : ℝ) (ht : t ∈ Icc (left i) (right i)) :
    Model (Rows.correction I k d a j) (center i) t (order i) (synthesize basis M s i j) :=
  synthesize_model hb hs (h j hj) ht

theorem scalar_sound (hb : basis.Valid) (h : B.Valid k d a) (hm : M.ValidRows Im k d a)
    (hc : ∀ i, scalar B M k i) :
    Checked k (Rows.q Im k d a) (Rows.r k d a) :=
  h.checked (hm.model hb (s := -1) (by norm_num)) hc

theorem pair_sound (hb : basis.Valid) (h : B.Valid k d a)
    (hm : M.ValidRows Im k d a) (hp : P.ValidRows Ip k d a)
    (hc : ∀ i, pair B M P k i) :
    Checked k (Rows.bilateralQ Im Ip k d a) (Rows.r k d a) ∧
    Checked k (Rows.dualQ Im Ip k d a) 0 := by
  have he (s : ℤ) (i : Panel) (j : ℕ) (hj : j ≤ degreeBound k)
      (t : ℝ) (ht : t ∈ Icc (left i) (right i)) :=
    half_model (RB.mem_ofInt s) (hm.model hb (s := -1) (by norm_num) i j hj t ht)
      (hp.model hb (s := 1) (by norm_num) i j hj t ht)
  have he₁ := he 1
  have he₂ := he (-1)
  simp only [Int.cast_one,Int.cast_neg] at he₁ he₂
  simp only [pair,Bool.and_eq_true,rowCount_eq] at hc
  exact ⟨h.checked he₁ (fun i => (hc i).1),checked_dual h.weight he₂ (fun i => (hc i).2)⟩

def singleton (F : FreeBoxes) (X : ℕ → RB) : Solutions :=
  ⟨fun _ => F,fun j k => if j = 0 then X k else RB.zero⟩

def edgeBoxes (M P : ℕ → RB) (s : ℤ) (i : Panel) :=
  paired (singleton minusFreeB M) (singleton plusFreeB P) s i 0

def edge (U : RB) (M P : ℕ → RB) (i : Panel) : Bool :=
  let checkFirst (p : Piece) := p.verify i U (edgeBoxes M P 1 i)
  checkFirst .initial && checkFirst .quadratic && checkFirst .zero &&
    checkFirst .negative && checkFirst .beyond && Piece.dual.verify i U (edgeBoxes M P (-1) i)

theorem edge_sound (hb : basis.Valid) {U : RB} {u : ℝ} (hu : U.Mem u)
    {Im : FiniteInverse (-1)} {Ip : FiniteInverse 1}
    {M P : ℕ → RB}
    (hm : ∀ j : FinIndex, (M (serial j).val).Mem (finiteSolution Im (envelope u) (repulsiveFree (-1) 1) j))
    (hp : ∀ j : FinIndex, (P (serial j).val).Mem (finiteSolution Ip (envelope u) (repulsiveFree 1 1) j))
    (hc : ∀ i, edge U M P i)
    (σ : ℝ) (hσ : |σ| = 1) :
    CompactBound (half σ (residual Im (envelope u) ((repulsiveFree (-1) 1).wave (-1)))
      (residual Ip (envelope u) ((repulsiveFree 1 1).wave 1))) := by
  let m := repulsiveFree (-1) 1
  let p := repulsiveFree 1 1
  let X := approximation Im (envelope u) (m.wave (-1))
  let Y := approximation Ip (envelope u) (p.wave 1)
  have hz (n : ℤ) (hn : n ∈ finiteNodes) := Rows.half_jets Im Ip m p σ (envelope_nodes u) hn
  have hy (s : ℤ) (i : Panel) (t : ℝ) (ht : t ∈ Icc (left i) (right i)) :
      Model (half s X Y) (center i) t (order i) (edgeBoxes M P s i) :=
    half_model (RB.mem_ofInt s)
      (synthesize_model (T := singleton minusFreeB M) (j := 0) hb (s := -1) (by norm_num)
        (b := m) (x := finiteSolution Im (envelope u) m)
        ⟨minusFree_mem,hm⟩ ht)
      (synthesize_model (T := singleton plusFreeB P) (j := 0) hb (s := 1) (by norm_num)
        (b := p) (x := finiteSolution Ip (envelope u) p)
        ⟨plusFree_mem,hp⟩ ht)
  simp only [edge,Bool.and_eq_true] at hc
  simp only [Vortex.Repulsive.residual,half_add] at hz ⊢
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hσ with rfl|rfl
  · have he : half 1 (envelope u) (envelope u) = envelope u := by
      funext t
      rw [half]
      ring
    rw [he]
    simp only [he] at hz
    have hy' := hy 1
    rw [Int.cast_one] at hy'
    refine envelope_direct hu hy' hz ?_
    intro i q hq
    obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,_⟩ := hc i
    cases q
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact absurd rfl hq
  · have he : half (-1) (envelope u) (envelope u) = 0 := by
      funext t
      simp [half]
    rw [he,zero_add]
    simp only [he,zero_add] at hz
    have hy' := hy (-1)
    rw [Int.cast_neg,Int.cast_one] at hy'
    exact envelope_dual hu hy' hz (fun i => (hc i).2)

end Compact.Fast
end
end TriangularVortexLattices.ExactCertificates
