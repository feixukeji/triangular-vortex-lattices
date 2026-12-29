import ExactCertificates.PeriodicBalls
import ExactCertificates.BandBalls
import ExactIntegration.QuadratureError
import ExactCertificates.BlockValidation

/-!
# Complete enclosures of the analytic interpolation entries

The quadrature error is incorporated before normalizing the value and
the derivative. In particular the derivative includes the contribution
of the error in the value via the off-diagonal jet term.
-/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Pole Interpolation
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

def bandAtB (dual : Bool) (j : Order) (n : ℤ) (t : RB) (k : ℕ) :=
  (bandB dual j n t k).reB.widen (Quadrature.bandRadius dual k)

theorem bandAt_mem (dual : Bool) (j : Order) (k : ℕ) {n : ℤ} {t : ℝ} {T : RB}
    (hT : T.Mem t) (hn : 0 ≤ n) (hn' : n ≤ 85) (ht : 0 ≤ t) (ht' : t ≤ 85) :
    (bandAtB dual j n T k).Mem
      (iteratedDeriv k (if dual then poleDual j n else poleColumn j n) t) :=
  RB.mem_widen _ (CB.mem_reB (band_mem dual j n hT k))
    (Quadrature.band_derivative_scaled dual j k hn hn' ht ht')

def dualB (m n : ℤ) (b c : Bool) : RB :=
  if n ∈ coreNodes then
    jetB m (periodicB (order c) n 0 (RB.ofInt m)) (periodicB (order c) n 1 (RB.ofInt m)) b
  else
    jetB m (bandAtB true (order c) n (RB.ofInt m) 0)
      (bandAtB true (order c) n (RB.ofInt m) 1) b

theorem finite_bound (n : ↥finiteNodes) : 0 ≤ n.val ∧ n.val ≤ 85 := by
  obtain ⟨h,h'⟩ := (mem_finiteNodes n.val).mp n.property
  have hn := n.property
  have hne : n.val ≠ 86 := by rintro he; rw [he] at hn; exact finiteNodes_check.2.2.1 hn
  exact ⟨h.1.le,by omega⟩

theorem dual_mem (m n : ↥finiteNodes) (b c : Bool) :
    (dualB m n b c).Mem (coordinate (dual n c) m b) := by
  unfold dualB dual
  split
  · exact periodic_coordinate _ _ _ _ (finite_node m).2
  have hm : 0 ≤ (m.val:ℝ) := by exact_mod_cast (finite_bound m).1
  have hm' : (m.val:ℝ) ≤ 85 := by exact_mod_cast (finite_bound m).2
  have hd := bandAt_mem true (order c) 1 (RB.mem_ofInt m.val)
    (finite_bound n).1 (finite_bound n).2 hm hm'
  have hv := bandAt_mem true (order c) 0 (RB.mem_ofInt m.val)
    (finite_bound n).1 (finite_bound n).2 hm hm'
  rw [iteratedDeriv_one] at hd
  rw [iteratedDeriv_zero] at hv
  exact jet_mem (finite_node m).2 hv hd b

def entryB (plus : Bool) (m n : ℤ) (b c : Bool) : RB :=
  let a := directB m n b c
  let d := dualB m n b c
  if plus then a.add d else a.sub d

theorem entry_mem (plus : Bool) (i j : FinIndex) :
    (entryB plus i.1 j.1 i.2 j.2).Mem (entry (if plus then 1 else -1) i j) := by
  have hd := direct_mem (finite_node i.1).2 (finite_node j.1).2 i.2 j.2
  have ht := dual_mem i.1 j.1 i.2 j.2
  have he (σ : ℝ) :
      entry σ i j = coordinate (direct j.1 j.2) i.1 i.2 +
        σ * coordinate (dual j.1 j.2) i.1 i.2 := by
    unfold entry coordinate
    rw [column_jet]
    cases i.2 <;> rfl
  rw [he]
  cases plus
  · simp only [Bool.false_eq_true, ite_false, neg_one_mul, ← sub_eq_add_neg]
    exact RB.mem_sub hd ht
  · simp only [ite_true, one_mul]
    exact RB.mem_add hd ht

open BlockData

def within (B : RB) (v : ℤ) (D : ℕ) : Prop :=
  (|B.mid * scale - v * 2^128| + (B.rad:ℤ) * scale) * D ≤ scale * 2^128

instance (B : RB) (v : ℤ) (D : ℕ) : Decidable (within B v D) := by
  unfold within; infer_instance

theorem within_sound {B : RB} {x : ℝ} {v : ℤ} {D : ℕ} (hd : 0 < D)
    (hx : B.Mem x) (hw : within B v D) :
    |x - (v:ℝ) / (scale:ℝ)| ≤ 1 / (D:ℝ) := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hd' : (0:ℝ) < D := by positivity
  have hw' : (|(B.mid:ℝ) * scale - v * 2^128| + (B.rad:ℝ) * scale) * D ≤
      (scale:ℝ) * 2^128 := by unfold within at hw; exact_mod_cast hw
  rw [le_div_iff₀ hd', ← mul_le_mul_iff_left₀ (show (0:ℝ) < scale * 2^128 by positivity),
    one_mul, mul_right_comm, ← abs_of_pos (show (0:ℝ) < scale * 2^128 by positivity),
    ← abs_mul]
  rw [abs_of_pos (show (0:ℝ) < scale * 2^128 by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hd'.le) hw'
  rw [show (x - (v:ℝ) / scale) * (scale * 2^128) =
    (B.mid * (scale:ℝ) - v * 2^128) + (x*2^128-B.mid)*scale by field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right hx hs.le

theorem inverse_of_balls (plus : Bool)
    (h : ∀ i j : FinIndex, within (entryB plus i.1 j.1 i.2 j.2)
      (val (centralRows plus) (serial i) (serial j)) 20000) :
    Nonempty (FiniteInverse (if plus then 1 else -1)) :=
  inverse_of_enclosure plus fun i j =>
    within_sound (by decide : 0 < 20000) (entry_mem plus i j) (h i j)

end TriangularVortexLattices.ExactCertificates.Bounds
