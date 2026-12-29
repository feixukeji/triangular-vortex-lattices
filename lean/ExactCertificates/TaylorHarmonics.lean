import ExactCertificates.TaylorPeriodic

/-!
# Grouping the periodic Taylor columns into sixteen harmonics

The phase and the pole order determine a short coefficient vector.
The same sixteen exponential derivatives serve every periodic column.
-/
namespace TriangularVortexLattices.ExactCertificates
open Spectrum Pole SQC Bounds Set
open scoped Real
namespace Compact

set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

def copies (j : Order) (k l : ℕ) : ℕ :=
  match j with
  | .simple => (if l < k then 1 else 0) + (if 0 < l ∧ l ≤ k then 1 else 0)
  | .double => if l = 0 then k else 2 * (k-l)

private def delta (l m : ℕ) : ℕ := if m = l then 1 else 0

private theorem simple_count : ∀ k l : Fin 16,
    copies .simple k.val l.val =
      ∑ i : Fin k.val, (delta l.val i.val + delta l.val (i.val+1)) := by decide +kernel

private theorem double_count : ∀ k l : Fin 16,
    copies .double k.val l.val =
      ∑ i : Fin k.val, (delta l.val 0 +
        ∑ a : Fin i.val, (delta l.val (a.val+1) + delta l.val (a.val+1))) := by decide +kernel

private theorem reconstruct (f : ℕ → ℂ) {m : ℕ} (hm : m < 16) :
    (∑ l : Fin 16, (delta l.val m : ℂ) * f l.val) = f m := by
  rw [Finset.sum_eq_single (⟨m,hm⟩ : Fin 16)]
  · simp [delta]
  · intro b _ hb
    simp [delta,show m ≠ b.val from fun h => hb (Fin.ext h.symm)]
  · simp

private theorem unroll (j : Order) (f : ℕ → ℂ) (k : Fin 16) :
    poly j f k.val = ∑ l : Fin 16, (copies j k.val l.val : ℂ) * f l.val := by
  cases j
  · simp only [poly,simple_count,Nat.cast_sum,Nat.cast_add,Finset.sum_mul,add_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 16)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib,reconstruct f (m := i.val) (by omega),
      reconstruct f (m := i.val+1) (by omega)]
  · simp only [poly,double_count,Nat.cast_sum,Nat.cast_add,Finset.sum_mul,add_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 16)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin 16))),reconstruct f (m := 0) (by decide),Finset.sum_comm
      (s := (Finset.univ : Finset (Fin 16)))]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_add_distrib,reconstruct f (m := a.val+1) (by omega)]

noncomputable def harmonicCoeff (j : Order) (n : ℤ) (l : Fin 16) :=
  (∑ k : Fin 16, (copies j k.val l.val : ℂ) * shifted k n) *
    Bounds.weight j * phase (l.val/18) (-(n:ℝ))

theorem regroup (j : Order) (n : ℤ) (f : ℕ → ℂ) :
    (∑ k : Fin 16, shifted k n * Bounds.weight j *
      poly j (fun l => phase (l/18) (-(n:ℝ)) * f l) k.val) =
    ∑ l : Fin 16, harmonicCoeff j n l * f l.val := by
  simp_rw [unroll, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [harmonicCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

def harmonicCoeffB (j : Order) (n : ℤ) (l : Fin 16) :=
  ((sumC fun k : Fin 16 => (shiftB k (RB.ofInt n)).mulInt (copies j k.val l.val)).mul
    (weightB j)).mul (phaseB (uB l.val) (RB.ofInt n).neg)

theorem harmonicCoeff_mem (j : Order) (n : ℤ) (l : Fin 16) :
    (harmonicCoeffB j n l).Mem (harmonicCoeff j n l) := by
  refine CB.mem_mul (CB.mem_mul (Bounds.sum_mem fun k => ?_) (weight_mem j))
    (phase_mem (u_mem l.val) (RB.mem_neg (RB.mem_ofInt n)))
  simpa only [Int.cast_natCast] using CB.mem_mulInt (copies j k.val l.val)
    (shifted_mem k (RB.mem_ofInt n))

def harmonicWaveB (dual : Bool) (d : ℕ) (i : Panel) (l : Fin 16) :=
  if dual then coreWaveB d (centerB i) (uB l.val)
  else coreDirectB d (centerB i) (uB l.val)

def harmonicB (dual : Bool) (j : Order) (n : ℤ) (i : Panel) (d : ℕ) : RB :=
  (sumC fun l : Fin 16 => (harmonicCoeffB j n l).mul (harmonicWaveB dual d i l)).reB

theorem harmonicB_mem (dual : Bool) (j : Order) (n : ℤ) (i : Panel) (d : ℕ) :
    (harmonicB dual j n i d).Mem
      (iteratedDeriv d (if dual then periodicDual j n else periodicDirect j n) (center i)) := by
  cases dual
  · rw [ite_eq_right (by decide : ¬false = true),periodic_direct_expansion]
    unfold shiftedDirect
    rw [regroup j n (fun l => coreDirectWave d (center i) (l/18))]
    exact CB.mem_reB (Bounds.sum_mem fun l => CB.mem_mul (harmonicCoeff_mem j n l)
      (coreDirect_mem d (center_mem i) (u_mem l.val)))
  · rw [ite_eq_left rfl,periodic_expansion]
    unfold shiftedWave
    rw [regroup j n (fun l => coreWave d (center i) (l/18))]
    exact CB.mem_reB (Bounds.sum_mem fun l => CB.mem_mul (harmonicCoeff_mem j n l)
      (coreWave_mem d (center_mem i) (u_mem l.val)))

def harmonicBoxes (dual : Bool) (j : Order) (n : ℤ) (i : Panel) : Boxes :=
  taylorBoxes (order i) (harmonicB dual j n i)
    (if dual then decayLimit 10 264 62 (order i) (leftB i)
     else decayLimit 4 120 62 (order i) (leftB i))

theorem harmonic_model (dual : Bool) (j : Order) (n : ℤ)
    {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (if dual then periodicDual j n else periodicDirect j n) (center i) t
      (order i) (harmonicBoxes dual j n i) := by
  have hl := (bounds i).1
  cases dual
  · have hb : (decayLimit 4 120 62 (order i) (leftB i)).Mem
        (4^(order i)*120*Real.exp (-(31/50)*left i)) := by
      simpa only [Nat.cast_ofNat, show (62:ℝ)/100 = 31/50 by norm_num] using
        decayLimit_mem 4 120 62 (order i) (left_mem i)
    refine taylor (order_ge i) (periodic_smooth j n _).1
      (fun k _ => harmonicB_mem false j n i k) hb ?_
    intro u hu
    have hu' := (segment ht hu).1
    refine (periodic_bounds j n _ (hl.trans hu')).1.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu'])) (by positivity)
  · have hb : (decayLimit 10 264 62 (order i) (leftB i)).Mem
        (10^(order i)*264*Real.exp (-(31/50)*left i)) := by
      simpa only [Nat.cast_ofNat, show (62:ℝ)/100 = 31/50 by norm_num] using
        decayLimit_mem 10 264 62 (order i) (left_mem i)
    refine taylor (order_ge i) (periodic_smooth j n _).2
      (fun k _ => harmonicB_mem true j n i k) hb ?_
    intro u hu
    have hu' := (segment ht hu).1
    refine (periodic_bounds j n _ (hl.trans hu')).2.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu'])) (by positivity)

end Compact
end TriangularVortexLattices.ExactCertificates

