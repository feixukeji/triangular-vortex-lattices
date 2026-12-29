import ExactEnergy.RepulsiveFastProof
import ExactEnergy.RepulsiveRowTests
import ExactEnergy.RepulsivePanelTests

/-!
# Combining the coefficient checks and Taylor checks

The same candidate row provides the norm bound, the positive far
bracket and the coefficients used in the compact Taylor tests.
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
namespace Packing

set_option maxRecDepth 6400
set_option maxHeartbeats 1600000

variable (H : Seeds) (V : Fast.basis.Valid)
  (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
  (hm : CloseMatrix (-1) false) (hp : CloseMatrix 1 true)

include H V Im hm in
theorem scalar_sound {k : Profile} (hr : allRows k (scalarRow k)) (ht : scalarPanels k) :
    ScalarRows Im k := by
  have he (i : ℕ) (hi : i ≤ degreeBound k) := Bool.and_eq_true_iff.mp (allRows_spec hr i hi)
  have hM := rows_valid H Im hm le_rfl plusBall_mem plusBall_mem minusBall_mem (k := k)
    (fun i hi => (he i hi).1)
  exact ⟨hM.size,fun i hi => (hM i hi).bracket.positive (he i hi).2,Fast.tableScalar_sound V hM ht⟩

include H V Im Ip hm hp

theorem pair_sound {k : Profile} {D A : RB}
    (hd : 1 ≤ d) (hD : D.Mem d) (hA : A.Mem a)
    (hr : allRows k (pairRow k D A)) (ht : pairPanels k D A) :
    BilateralRows Im Ip k d a := by
  have he := allRows_spec hr
  have hM := rows_valid H Im hm hd hD hA minusBall_mem (k := k)
    (fun i hi => (checkPair_spec (he i hi)).1)
  have hP := rows_valid H Ip hp hd hD hA plusBall_mem (k := k)
    (fun i hi => (checkPair_spec (he i hi)).2.1)
  obtain ⟨hv,hw⟩ := Fast.tablePair_sound V hd hD hA hM hP ht
  exact ⟨hM.size,hP.size,fun σ hσ i hi =>
    pair_positive (hM i hi) (hP i hi) (he i hi) hσ,hv,hw⟩

theorem edge_sound {U : RB} {u : ℝ} (hu : U.Mem u) (hr : edgeRow U) (ht : edgePanels U) :
    BilateralChecks Im Ip (envelope u) 1 := by
  obtain ⟨hm',hp',_⟩ := checkPair_spec hr
  have hM := edge_minus H Im hm hu hm'
  have hP := edge_plus H Ip hp hu hp'
  exact ⟨hM.size,hP.size,fun _ hσ => pair_positive hM hP hr hσ,
    Fast.tableEdge_sound V hu hM hP ht⟩

theorem small_sound {n : ℤ} (hn : 1 ≤ n) (hr : smallRows n) (ht : smallPanels n) :
    SmallRows Im Ip n := by
  have hd : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨pair_sound H V Im Ip hm hp hd (RB.mem_ofInt n)
      (upperB_mem hd (RB.mem_ofInt n)) hr.1 ht.1,
    pair_sound H V Im Ip hm hp hd (RB.mem_ofInt n)
      (lowerB_mem hd (RB.mem_ofInt n)) hr.2 ht.2⟩

theorem combine (hr : RowTests) (ht : PanelTests) : FiniteTests Im Ip := by
  have hu : (RB.ofFrac 1 30).Mem (1/30) := by simpa using RB.mem_ofFrac 1 (q := 30) (by decide)
  refine ⟨scalar_sound H V Im hm hr.minus ht.minus,scalar_sound H V Im hm hr.plus ht.plus,?_,?_,?_,
    edge_sound H V Im Ip hm hp RB.mem_zero hr.left ht.left,
    edge_sound H V Im Ip hm hp hu hr.right ht.right⟩
  · simpa only [Int.cast_ofNat] using
      small_sound H V Im Ip hm hp (by decide : (1:ℤ) ≤ 3) hr.three ht.three
  · simpa only [Int.cast_ofNat] using
      small_sound H V Im Ip hm hp (by decide : (1:ℤ) ≤ 4) hr.four ht.four
  · simpa only [Int.cast_ofNat] using
      small_sound H V Im Ip hm hp (by decide : (1:ℤ) ≤ 7) hr.seven ht.seven

omit Im Ip in
theorem certificates (hr : RowTests) (ht : PanelTests) :
    ∃ (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1), FiniteTests Im Ip := by
  obtain ⟨m⟩ := inverse_of_enclosure false
    (fun i j => (hm i j).trans (by norm_num : (1:ℝ)/10^14 ≤ 1/20000))
  obtain ⟨p⟩ := inverse_of_enclosure true
    (fun i j => (hp i j).trans (by norm_num : (1:ℝ)/10^14 ≤ 1/20000))
  exact ⟨m,p,combine H V m p hm hp hr ht⟩

end Packing

end Rows
end Vortex.Repulsive
end
