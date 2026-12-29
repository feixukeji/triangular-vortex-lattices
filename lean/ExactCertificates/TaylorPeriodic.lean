import ExactCertificates.TaylorWaves
import ExactCertificates.PeriodicBalls

/-!
# Taylor models of the periodic poles

Both signs use the same finite phase shifts. Exact finite sums give
the center derivatives, and the exponential bounds of the two core
spectra apply on the entire panel.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open MeasureTheory Spectrum Pole SQC Bounds Set
open scoped Real
namespace Compact
set_option maxRecDepth 4000
set_option maxHeartbeats 2200000

noncomputable def coreDirectWave (d : ℕ) (t y : ℝ) :=
  rate (coreWidth y)^d * Complex.exp (rate (coreWidth y) * t)

noncomputable def shiftedDirect (d : ℕ) (t n : ℝ) (l : ℕ) :=
  phase (l/18) (-n) * coreDirectWave d t (l/18)

section
attribute [local instance] Expansion.finiteMeasure Expansion.finiteSingleton

theorem direct_expansion {ι : Type} [Fintype ι] (E : Expansion ι) (d : ℕ) (t : ℝ) :
    iteratedDeriv d E.coreDirect t = (∑ i, E.a i * coreDirectWave d t (E.u i)).re := by
  rw [Expansion.coreDirect,Waves.iterated]
  simp only [Waves.moment,integral_count]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Waves.term,Waves.coeff]
  change rate (coreWidth (E.u i))^d * E.a i * Complex.exp (rate (coreWidth (E.u i)) * t) = _
  unfold coreDirectWave
  ring
end

theorem periodic_direct_expansion (j : Order) (n : ℤ) (d : ℕ) (t : ℝ) :
    iteratedDeriv d (periodicDirect j n) t =
    (∑ k, shifted k n * Bounds.weight j * poly j (shiftedDirect d t n) k.val).re := by
  cases j
  · rw [periodicDirect,direct_expansion,Fintype.sum_sigma]
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type,poly,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [simpleExpansion,sFreq,ite_true,Bool.false_eq_true,ite_false,Bounds.weight,
      shiftedDirect,mul_add,mul_assoc]
  · rw [periodicDirect,direct_expansion,Fintype.sum_sigma]
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_sigma,poly,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_option,Fintype.sum_prod_type,mul_add,Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [doubleExpansion,dFreq,Bounds.weight,shiftedDirect,mul_assoc]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_bool]
    simp only [doubleExpansion,dFreq,Bounds.weight,shiftedDirect,mul_add,mul_assoc]

def coreDirectB (d : ℕ) (t y : RB) :=
  waveB ((CB.mk2 HB₀ y.neg).mulRB betaB) CB.one d t

def shiftedDirectB (d : ℕ) (t n : RB) (l : ℕ) :=
  (phaseB (uB l) n.neg).mul (coreDirectB d t (uB l))

def periodicDirectB (j : Order) (n : ℤ) (d : ℕ) (t : RB) :=
  (sumC fun k : Fin 16 => ((shiftB k (RB.ofInt n)).mul (weightB j)).mul
     (polyB j (shiftedDirectB d t (RB.ofInt n)) k.val)).reB

theorem coreDirect_mem (d : ℕ) {T Y : RB} {t y : ℝ} (ht : T.Mem t) (hy : Y.Mem y) :
    (coreDirectB d T Y).Mem (coreDirectWave d t y) := by
  have hw : ((CB.mk2 HB₀ Y.neg).mulRB betaB).Mem (coreWidth y) := by
    simpa [coreWidth,sub_eq_add_neg] using
      CB.mem_mulRB beta_mem (CB.mem_mk2 H_mem (RB.mem_neg hy))
  simpa only [coreDirectB,coreDirectWave,mul_one] using wave_mem hw CB.mem_one d ht

theorem periodicDirect_mem (j : Order) (n : ℤ) (d : ℕ) {T : RB} {t : ℝ} (ht : T.Mem t) :
    (periodicDirectB j n d T).Mem (iteratedDeriv d (periodicDirect j n) t) := by
  rw [periodic_direct_expansion]
  apply CB.mem_reB
  apply Bounds.sum_mem
  intro k
  refine CB.mem_mul (CB.mem_mul (shifted_mem k (RB.mem_ofInt n)) (weight_mem j)) ?_
  apply poly_mem
  intro i
  exact CB.mem_mul (phase_mem (u_mem i) (RB.mem_neg (RB.mem_ofInt n)))
    (coreDirect_mem d ht (u_mem i))

theorem periodic_bounds (j : Order) (n : ℤ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv k (periodicDirect j n) t| ≤ 4^k * 120 * Real.exp (-(31/50)*t) ∧
    |iteratedDeriv k (periodicDual j n) t| ≤ 10^k * 264 * Real.exp (-(31/50)*t) := by
  cases j
  · exact ⟨(simpleExpansion n).core_direct_bound (simple_mass_le n) k ht,
      (simpleExpansion n).core_dual_bound (simple_mass_le n) k ht⟩
  · exact ⟨(doubleExpansion n).core_direct_bound (double_mass_le n) k ht,
      (doubleExpansion n).core_dual_bound (double_mass_le n) k ht⟩

def periodicBoxes (dual : Bool) (j : Order) (n : ℤ) (i : Panel) :=
  if dual then
    taylorBoxes (order i) (fun k => periodicB j n k (centerB i))
      (decayLimit 10 264 62 (order i) (leftB i))
  else
    taylorBoxes (order i) (fun k => periodicDirectB j n k (centerB i))
      (decayLimit 4 120 62 (order i) (leftB i))

theorem periodic_model (dual : Bool) (j : Order) (n : ℤ)
    {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (if dual then periodicDual j n else periodicDirect j n) (center i) t
      (order i) (periodicBoxes dual j n i) := by
  have hl := (bounds i).1
  cases dual
  · have hb : (decayLimit 4 120 62 (order i) (leftB i)).Mem
        (4^(order i)*120*Real.exp (-(31/50)*left i)) := by
      simpa only [Nat.cast_ofNat, show (62:ℝ)/100 = 31/50 by norm_num] using
        decayLimit_mem 4 120 62 (order i) (left_mem i)
    refine taylor (order_ge i) (periodic_smooth j n _).1
      (fun k _ => periodicDirect_mem j n k (center_mem i)) hb ?_
    intro u hu
    have hu' := (segment ht hu).1
    refine (periodic_bounds j n _ (hl.trans hu')).1.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu'])) (by positivity)
  · have hb : (decayLimit 10 264 62 (order i) (leftB i)).Mem
        (10^(order i)*264*Real.exp (-(31/50)*left i)) := by
      simpa only [Nat.cast_ofNat, show (62:ℝ)/100 = 31/50 by norm_num] using
        decayLimit_mem 10 264 62 (order i) (left_mem i)
    refine taylor (order_ge i) (periodic_smooth j n _).2
      (fun k _ => periodic_mem j n k (center_mem i)) hb ?_
    intro u hu
    have hu' := (segment ht hu).1
    refine (periodic_bounds j n _ (hl.trans hu')).2.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu'])) (by positivity)

end Compact
end
end TriangularVortexLattices.ExactCertificates
