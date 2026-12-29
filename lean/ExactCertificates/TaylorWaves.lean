import ExactCertificates.TaylorPanels
import ExactCertificates.EntryBalls

/-!
# Nonperiodic columns on the Taylor panels

Center coefficients use the 56-point rule on each frequency panel.
The last coefficient uses an integral bound on the exact spectrum.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open MeasureTheory Spectrum Pole SQC Bounds Set Quadrature
open scoped Real
namespace Compact

set_option maxRecDepth 3200
set_option maxHeartbeats 950000

theorem band_direct_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (B : Band μ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv m B.spectrum.normalized.profile t| ≤ (15*π/18)^m * B.spectrum.mass := by
  refine (B.direct_derivative m ht).trans ?_
  rw [Waves.absMoment,Spectrum.mass,← integral_const_mul]
  refine integral_mono (B.spectrum.normalized.coeff_int m).norm
    (B.spectrum.integrable.norm.const_mul _) ?_
  intro y
  change ‖B.spectrum.normalized.coeff m y‖ ≤ (15*π/18)^m * ‖B.spectrum.weight y‖
  rw [Waves.coeff,norm_mul,norm_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ m) (norm_nonneg _)
  change ‖rate (bandWidth (B.freq y))‖ ≤ _
  rw [direct_rate,norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  exact (mul_le_mul_of_nonneg_left (B.bound y) Real.pi_pos.le).trans_eq (by ring)

theorem pole_direct_bound (j : Order) (n : ℤ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv m (poleColumn j n) t| ≤ (15*π/18)^m * 120 :=
  (band_direct_bound (poleBand j n) m ht).trans
    (mul_le_mul_of_nonneg_left (pole_mass j n) (by positivity))

def powR (x : RB) : ℕ → RB
  | 0 => RB.ofInt 1
  | n+1 => (powR x n).mul x

theorem powR_mem {X : RB} {x : ℝ} (hx : X.Mem x) (m : ℕ) : (powR X m).Mem (x^m) := by
  induction m with
  | zero => simpa [powR] using RB.mem_ofInt 1
  | succ m ih => rw [pow_succ]; exact RB.mem_mul ih hx

def directLimit (mass m : ℕ) : RB :=
  (powR ((piR.mulInt 15).divNat 18) m).mul (RB.ofInt mass)

theorem directLimit_mem (mass m : ℕ) :
    (directLimit mass m).Mem ((15*π/18)^m * mass) := by
  have hp : ((piR.mulInt 15).divNat 18).Mem (15*π/18) := by
    simpa using RB.mem_divNat (k := 18) (by decide) (RB.mem_mulInt 15 mem_piR)
  exact RB.mem_mul (powR_mem hp _) (by simpa using RB.mem_ofInt (mass:ℤ))

def decayLimit (r mass gap m : ℕ) (L : RB) : RB :=
  (RB.ofInt (r^m*mass:ℤ)).mul (rbexp ((RB.ofFrac (-(gap:ℤ)) 100).mul L))

theorem decayLimit_mem (r mass gap m : ℕ) {L : RB} {l : ℝ} (hl : L.Mem l) :
    (decayLimit r mass gap m L).Mem ((r:ℝ)^m*mass*Real.exp (-(gap/100)*l)) := by
  have ha : (RB.ofInt (r^m*mass:ℤ)).Mem ((r:ℝ)^m*mass) := by
    simpa using RB.mem_ofInt (r^m*mass:ℤ)
  have hg : (RB.ofFrac (-(gap:ℤ)) 100).Mem (-(gap/100)) := by
    simpa [neg_div] using RB.mem_ofFrac (-(gap:ℤ)) (q := 100) (by decide)
  exact RB.mem_mul ha (mem_rbexp (RB.mem_mul hg hl))

def poleBoxes (dual : Bool) (j : Order) (n : ℤ) (i : Panel) :=
  taylorBoxes (order i) (bandAtB dual j n (centerB i))
    (if dual then decayLimit 14 408 69 (order i) (leftB i) else directLimit 120 (order i))

theorem pole_model (dual : Bool) (j : Order) {n : ℤ} (hn : 0 ≤ n) (hn' : n ≤ 85)
    {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (if dual then poleDual j n else poleColumn j n) (center i) t
      (order i) (poleBoxes dual j n i) := by
  obtain ⟨hl,hx,hy,hr⟩ := bounds i
  have hd (k : ℕ) (_ : k < order i) :=
    bandAt_mem dual j k (center_mem i) hn hn' (hl.trans hx) (by linarith)
  cases dual
  · have hb : (directLimit 120 (order i)).Mem ((15*π/18)^(order i) * 120) := by
      simpa using directLimit_mem 120 (order i)
    exact taylor (order_ge i) (poleColumn_smooth _ _ _) hd hb
      (fun u hu => pole_direct_bound j n _ (hl.trans (segment ht hu).1))
  · have hb : (decayLimit 14 408 69 (order i) (leftB i)).Mem
        (14^(order i)*408*Real.exp (-(69/100)*left i)) := by
      simpa using decayLimit_mem 14 408 69 (order i) (left_mem i)
    refine taylor (order_ge i) ((poleBand j n).spectrum.dual.normalized.smooth _) hd hb ?_
    intro u hu
    have hu' := (segment ht hu).1
    refine (pole_dual_decay j n _ (hl.trans hu')).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu'])) (by positivity)

end Compact
end
end TriangularVortexLattices.ExactCertificates
