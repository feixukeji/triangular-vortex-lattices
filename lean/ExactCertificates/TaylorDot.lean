import ExactCertificates.TaylorBasis
import ExactCertificates.PackedRows

/-!
# Packed evaluation of the 78 Fourier coefficients

A block holds twenty independent solutions against 54 Taylor orders.
The packing theorem propagates both coefficient uncertainty and Taylor
uncertainty. The order of every panel is at most 48, so the block has
room for the last remainder as well.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Set Pole Bounds Vortex.Repulsive Interpolation
namespace Compact.Fast
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800

structure Solutions where
  free : ℕ → FreeBoxes
  X : ℕ → ℕ → RB

def Solutions.row (T : Solutions) (j : ℕ) : ℕ → RB
  | 0 => (T.free j).background
  | 1 => (T.free j).periodic
  | 2 => (T.free j).doublePole
  | 3 => (T.free j).simplePole
  | k+4 => T.X j k

def Solutions.Valid (T : Solutions) (j : ℕ) (b : Free) (x : Coeff FinIndex) :=
  (T.free j).Mem b ∧ ∀ m : FinIndex, (T.X j (serial m).val).Mem (x m)

noncomputable def amplitude (b : Free) (x : Coeff FinIndex) : ℕ → ℝ
  | 0 => b.background
  | 1 => b.periodic
  | 2 => b.doublePole
  | 3 => b.simplePole
  | k+4 => if h : k < 74 then x (serial.symm ⟨k,h⟩) else 0

theorem row_mem {T : Solutions} {j : ℕ} {b : Free} {x : Coeff FinIndex}
    (h : T.Valid j b x) (l : ℕ) (hl : l < 78) :
    (T.row j l).Mem (amplitude b x l) := by
  rcases l with _|_|_|_|l
  · exact h.1.1
  · exact h.1.2.1
  · exact h.1.2.2.1
  · exact h.1.2.2.2
  · have hl' : l < 74 := by omega
    simpa only [Solutions.row,amplitude,dite_eq_left hl',Equiv.apply_symm_apply] using
      h.2 (serial.symm ⟨l,hl'⟩)

theorem synthesis_eq (σ : ℝ) (b : Free) (x : Coeff FinIndex) :
    b.wave σ + Vortex.Repulsive.wave σ x =
      fun t => ∑ l ∈ Finset.range 78, amplitude b x l * signal σ l t := by
  funext t
  rw [Pi.add_apply,wave_eq_sum,show 78 = 4+74 by rfl,Finset.sum_range_add,
    ← sum_serial]
  apply congrArg₂ (· + ·)
  · simp [Finset.sum_range_succ,Free.wave,amplitude,signal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm,amplitude,signal,dite_eq_left (serial j).isLt,Equiv.symm_apply_apply,
    ← (serial_correct j).1,← (serial_correct j).2,mul_comm]

def packedDot (T : Solutions) (Y : ℕ → Boxes) (m j d : ℕ) : RB :=
  PackedRows.block (fun l => T.row (j/20*20+l)) (fun r k => if r ≤ m then Y k r else RB.zero)
    (j%20) d

theorem packedDot_mem {T : Solutions} {Y : ℕ → Boxes} {j m d : ℕ} {x y : ℕ → ℝ}
    (hx : ∀ k < 78, (T.row j k).Mem (x k))
    (hy : ∀ k < 78, (Y k d).Mem (y k)) (hd : d ≤ m) (hm : m < 54) :
    (packedDot T Y m j d).Mem (∑ k ∈ Finset.range 78, x k * y k) := by
  refine PackedRows.block_mem (Nat.mod_lt j (by decide)) (hd.trans_lt hm) ?_ ?_
  · rw [Nat.mul_comm,Nat.div_add_mod]
    exact hx
  · simp only [hd,ite_true]
    exact hy

theorem packedDot_model {T : Solutions} {Y : ℕ → Boxes} {j m : ℕ}
    {x : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {c t : ℝ}
    (hx : ∀ k < 78, (T.row j k).Mem (x k))
    (hy : ∀ k < 78, Model (F k) c t m (Y k)) (hm : m < 54) :
    Model (fun u => ∑ k ∈ Finset.range 78, x k * F k u) c t m (packedDot T Y m j) := by
  have hdata (k : ℕ) : ∃ p : ℕ → ℝ, k < 78 →
      (∀ d ≤ m, (Y k d).Mem (p d)) ∧ p 0 = F k c ∧ p 1 = deriv (F k) c ∧
        F k t = ∑ d ∈ Finset.range (m+1), p d * (t-c)^d := by
    by_cases hk : k < 78
    · obtain ⟨p,hp⟩ := (hy k hk).2
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun h => False.elim (hk h)⟩
  choose p hp using hdata
  have hder : HasDerivAt (fun u => ∑ k ∈ Finset.range 78, x k * F k u)
      (∑ k ∈ Finset.range 78, x k * deriv (F k) c) c :=
    HasDerivAt.fun_sum fun k hk =>
      ((hy k (Finset.mem_range.mp hk)).1.hasDerivAt.const_mul (x k))
  refine ⟨hder.differentiableAt,fun d => ∑ k ∈ Finset.range 78, x k * p k d,?_,?_,?_,?_⟩
  · exact fun d hd => packedDot_mem hx (fun k hk => (hp k hk).1 d hd) hd hm
  · exact Finset.sum_congr rfl fun k hk => by rw [(hp k (Finset.mem_range.mp hk)).2.1]
  · rw [hder.deriv]
    exact Finset.sum_congr rfl fun k hk => by rw [(hp k (Finset.mem_range.mp hk)).2.2.1]
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.range (m+1))]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(hp k (Finset.mem_range.mp hk)).2.2.2,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

def synthesize (B : Basis) (T : Solutions) (s : ℤ) (i : Panel) (j : ℕ) :=
  packedDot T (B.columnB (RB.ofInt s) i) (order i) j

theorem synthesize_model {B : Basis} (h : B.Valid) {T : Solutions} {s : ℤ} {σ : ℝ}
    (hs : (s:ℝ) = σ) {j : ℕ} {b : Free} {x : Coeff FinIndex}
    (hv : T.Valid j b x) {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (b.wave σ + Vortex.Repulsive.wave σ x) (center i) t (order i)
      (synthesize B T s i j) := by
  rw [synthesis_eq]
  exact packedDot_model (row_mem hv) (h.column_model (hs ▸ RB.mem_ofInt s) ht)
    (by unfold order; split_ifs <;> decide)

end Compact.Fast
end
end TriangularVortexLattices.ExactCertificates
