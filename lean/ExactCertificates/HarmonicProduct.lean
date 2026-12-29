import ExactCertificates.HarmonicTable
import ExactCertificates.PackedRows

/-!
# Computing the periodic part simultaneously

The real part of a dot product of sixteen complex numbers is a dot
product of 32 real numbers. We pad this to 78 positions for the same
checked matrix product used in the final Fourier synthesis. Dividing
by the factorial before packing keeps the high orders small.
-/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
open SQC Bounds Pole Spectrum Finset Set
open scoped Real

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def expandB (negate : Bool) (a : Fin 16 → CB) (k : ℕ) : RB :=
  if h : k < 16 then (a ⟨k,h⟩).reB
  else if e : k < 32 then
    let c := (a ⟨k-16,by omega⟩).mulI.reB
    if negate then c else c.neg
  else RB.zero

noncomputable def expandR (negate : Bool) (a : Fin 16 → ℂ) (k : ℕ) : ℝ :=
  if h : k < 16 then (a ⟨k,h⟩).re
  else if e : k < 32 then
    let c := (a ⟨k-16,by omega⟩).im
    if negate then -c else c
  else 0

theorem expand_mem {a : Fin 16 → CB} {b : Fin 16 → ℂ}
    (ha : ∀ l, (a l).Mem (b l)) (s : Bool) (k : ℕ) :
    (expandB s a k).Mem (expandR s b k) := by
  unfold expandB expandR
  split
  · exact CB.mem_reB (ha _)
  split
  next hk =>
    have hv := CB.mem_reB (CB.mem_mulI (ha ⟨k-16,by omega⟩))
    simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] at hv
    cases s
    · simpa using RB.mem_neg hv
    · exact hv
  exact RB.mem_zero

theorem expand_dot (a b : Fin 16 → ℂ) :
    (∑ k ∈ range 78, expandR true a k * expandR false b k) =
    (∑ k, a k * b k).re := by
  rw [show 78 = 32 + 46 by rfl,sum_range_add]
  have hz : (∑ k ∈ range 46, expandR true a (32+k) * expandR false b (32+k)) = 0 := by
    apply sum_eq_zero
    intro k _
    simp [expandR,show ¬32+k < 16 by omega]
  rw [hz,add_zero,show 32 = 16+16 by rfl,sum_range_add,← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range,← sum_add_distrib,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := i.isLt
  simp [expandR,h,show ¬16+i.val < 16 by omega,show 16+i.val < 32 by omega,
    Complex.mul_re,sub_eq_add_neg]

noncomputable def wave (d : Bool) (i : Panel) (k : ℕ) (l : Fin 16) : ℂ :=
  if d then coreWave k (center i) (l.val/18) else coreDirectWave k (center i) (l.val/18)

def wavesB (d : Bool) (i : Panel) (k : ℕ) (l : Fin 16) : CB :=
  (harmonicWaveB d k i l).divNat k.factorial

theorem waves_mem (d : Bool) (i : Panel) (k : ℕ) (l : Fin 16) :
    (wavesB d i k l).Mem (wave d i k l / k.factorial) := by
  apply CB.mem_divNat (Nat.factorial_pos _)
  cases d
  · exact coreDirect_mem k (center_mem i) (u_mem l.val)
  · exact coreWave_mem k (center_mem i) (u_mem l.val)

def leftTable (a : ℕ) := expandB true (cache a)
def rightTable (d : Bool) (i : Panel) (k : ℕ) :=
  if k < order i then expandB false (wavesB d i k) else fun _ => RB.zero

def approx (d : Bool) (i : Panel) (a k : ℕ) : RB :=
  (PackedRows.block leftTable (rightTable d i) a k).mulInt k.factorial

theorem approx_mem (d : Bool) (i : Panel) (a : Fin 20) (k : ℕ) (hk : k < order i) :
    (approx d i a.val k).Mem
      (iteratedDeriv k (if d then periodicDual (poleOrder a.val) (listedNode a.val)
        else periodicDirect (poleOrder a.val) (listedNode a.val)) (center i)) := by
  let x := harmonicCoeff (poleOrder a.val) (listedNode a.val)
  let y := fun l => wave d i k l / k.factorial
  have hd : order i < 54 := by unfold order; split_ifs <;> decide
  have hy (l : ℕ) (_ : l < 78) : (rightTable d i k l).Mem (expandR false y l) := by
    rw [rightTable,ite_eq_left hk]
    exact expand_mem (waves_mem d i k) false l
  have he := RB.mem_mulInt (k.factorial:ℤ) (PackedRows.block_mem (X := leftTable)
    (Y := rightTable d i) a.isLt (hk.trans hd)
    (x := expandR true x) (y := expandR false y)
    (fun l _ => expand_mem (cache_mem a) true l) hy)
  rw [expand_dot,Int.cast_natCast] at he
  have hg : (k.factorial:ℝ) * (∑ l, x l * y l).re =
      (∑ l, x l * wave d i k l).re := by
    rw [← Complex.re_ofReal_mul,Finset.mul_sum]
    refine congrArg Complex.re (sum_congr rfl fun l _ => ?_)
    simp only [y,Complex.ofReal_natCast]
    rw [mul_left_comm, mul_div_cancel₀ _ (by exact_mod_cast (Nat.factorial_pos k).ne')]
  rw [hg] at he
  cases d
  · rw [ite_eq_right (by decide : ¬false = true),periodic_direct_expansion]
    unfold shiftedDirect
    rw [regroup _ _ (fun l => coreDirectWave k (center i) (l/18))]
    exact he
  · rw [ite_eq_left rfl,periodic_expansion]
    unfold shiftedWave
    rw [regroup _ _ (fun l => coreWave k (center i) (l/18))]
    exact he

def packedBoxes (d : Bool) (i : Panel) (a : Fin 20) : Boxes :=
  taylorBoxes (order i) (approx d i a.val)
    (if d then decayLimit 10 264 62 (order i) (leftB i)
     else decayLimit 4 120 62 (order i) (leftB i))

theorem packed_model (d : Bool) (a : Fin 20) {i : Panel} {t : ℝ}
    (ht : t ∈ Icc (left i) (right i)) :
    Model (if d then periodicDual (poleOrder a.val) (listedNode a.val)
      else periodicDirect (poleOrder a.val) (listedNode a.val))
      (center i) t (order i) (packedBoxes d i a) := by
  have hl := (bounds i).1
  cases d
  · have hb : (decayLimit 4 120 62 (order i) (leftB i)).Mem
        (4^(order i)*120*Real.exp (-(31/50)*left i)) := by
      simpa only [Nat.cast_ofNat, show (62:ℝ)/100 = 31/50 by norm_num] using
        decayLimit_mem 4 120 62 (order i) (left_mem i)
    refine taylor (order_ge i) (periodic_smooth _ _ _).1
      (approx_mem false i a) hb ?_
    intro u hu
    have hu' := (segment ht hu).1
    refine (periodic_bounds _ _ _ (hl.trans hu')).1.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu'])) (by positivity)
  · have hb : (decayLimit 10 264 62 (order i) (leftB i)).Mem
        (10^(order i)*264*Real.exp (-(31/50)*left i)) := by
      simpa only [Nat.cast_ofNat, show (62:ℝ)/100 = 31/50 by norm_num] using
        decayLimit_mem 10 264 62 (order i) (left_mem i)
    refine taylor (order_ge i) (periodic_smooth _ _ _).2
      (approx_mem true i a) hb ?_
    intro u hu
    have hu' := (segment ht hu).1
    refine (periodic_bounds _ _ _ (hl.trans hu')).2.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu'])) (by positivity)

def position (j : Order) (n : ℤ) : ℕ :=
  2 * ([1,3,4,7,9,12,13,16,19,21] : List ℤ).idxOf n + if j = .simple then 1 else 0

def boxes (d : Bool) (j : Order) (n : ℤ) (i : Panel) : Boxes :=
  let a := position j n
  if h : a < 20 ∧ j = poleOrder a ∧ n = listedNode a then packedBoxes d i ⟨a,h.1⟩
  else harmonicBoxes d j n i

theorem model (d : Bool) (j : Order) (n : ℤ) {i : Panel} {t : ℝ}
    (ht : t ∈ Icc (left i) (right i)) :
    Model (if d then periodicDual j n else periodicDirect j n)
      (center i) t (order i) (boxes d j n i) := by
  unfold boxes
  dsimp only
  by_cases h : position j n < 20 ∧ j = poleOrder (position j n) ∧ n = listedNode (position j n)
  · rw [dif_pos h]
    have he := packed_model d ⟨position j n,h.1⟩ ht
    simpa only [← h.2.1,← h.2.2] using he
  rw [dif_neg h]
  exact harmonic_model d j n ht

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
