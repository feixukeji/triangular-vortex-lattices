import ExactCertificates.SampleSound
import ExactCertificates.SampleTable
import ExactCertificates.VanishingEntries

/-!
# From packed sample checks to the top right block

After unpacking the two dot products, add the analytic remainder, then
normalize the jet. The direct matrix is zero in this rectangular block.
-/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Interpolation Pole BlockData Quadrature
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

def sampleBand (p : ℤ × ℤ) (i j : ℕ) : RB :=
  (packedB p 1680 i j).widen (bandRadius true (derivNo i))

def sampleJet (p : ℤ × ℤ) (i j : ℕ) : RB :=
  jetB (listedNode i) (sampleBand p (2 * (i/2)) j)
    (sampleBand p (2 * (i/2) + 1) j) (listedSlope i)

def sampleEntry (p : ℤ × ℤ) (plus : Bool) (i j : ℕ) : RB :=
  if plus then sampleJet p i j else (sampleJet p i j).neg

def sampleCheck (p : ℤ × ℤ) (k : ℕ) : Prop :=
  ∀ r : Fin 2, ∀ j : Fin 54, ∀ plus : Bool,
    within (sampleEntry p plus (2*k+r.val) j.val)
      (val (centralRows plus) (2*k+r.val) (20+j.val)) (10^15)

instance (p : ℤ × ℤ) (k : ℕ) : Decidable (sampleCheck p k) := by
  unfold sampleCheck; infer_instance

variable {p : ℤ × ℤ}

private theorem band_sample_mem (hp : Valid 0 1680 p) {i j : ℕ} (hi : i < 20) (hj : j < 54) :
    (packedB p 1680 i j).Mem
      (bandSum true (which j) (freq j) (position i) (derivNo i)).re := by
  rw [samples_eq]
  refine packedB_mem weightedWave sampleD waveTerm densityTerm weightedWave_mem
    sampleD_mem ?_ le_rfl hi hj ?_
  · rw [hp.2,contribution]
    simp only [Nat.zero_add]
    rfl
  intro s hs
  have h := hp.1 ⟨s,hs⟩
  rw [Nat.zero_add] at h
  exact ⟨fun k hk => h.1 ⟨k,hk⟩,fun k hk => h.2 ⟨k,hk⟩⟩

private theorem position_table : ∀ i : Fin 20,
    0 ≤ listedNode i.val ∧ listedNode i.val ≤ 85 ∧
    listedNode (2*(i.val/2)) = listedNode i.val ∧
    listedNode (2*(i.val/2)+1) = listedNode i.val ∧
    derivNo (2*(i.val/2)) = 0 ∧ derivNo (2*(i.val/2)+1) = 1 := by decide +kernel

private theorem frequency_table : ∀ j : Fin 54,
    0 ≤ listedNode (20+j.val) ∧ listedNode (20+j.val) ≤ 85 := by decide +kernel

theorem sampleBand_mem (hp : Valid 0 1680 p) {i j : ℕ} (hi : i < 20) (hj : j < 54) :
    (sampleBand p i j).Mem (iteratedDeriv (derivNo i)
      (poleDual (order (listedSlope (20+j))) (listedNode (20+j))) (listedNode i)) := by
  have hm := position_table ⟨i,hi⟩
  have hn := frequency_table ⟨j,hj⟩
  have h := band_sample_mem hp hi hj
  have e : (position i : ℝ) = (listedNode i : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hm.1)
  have e' : (freq j : ℤ) = listedNode (20+j) := Int.toNat_of_nonneg hn.1
  rw [e,e'] at h
  refine RB.mem_widen _ h ?_
  exact band_derivative_scaled true (which j) (derivNo i) hn.1 hn.2
    (by exact_mod_cast hm.1) (by exact_mod_cast hm.2.1)

theorem sampleJet_mem (hp : Valid 0 1680 p) {i j : ℕ} (hi : i < 20) (hj : j < 54)
    (hm : listedNode i % 36 ∈ residues) :
    (sampleJet p i j).Mem (coordinate
      (poleDual (order (listedSlope (20+j))) (listedNode (20+j))) (listedNode i) (listedSlope i)) := by
  obtain ⟨_,_,he,he',hd,hd'⟩ := position_table ⟨i,hi⟩
  have hv := sampleBand_mem hp (show 2*(i/2) < 20 by omega) hj
  have hw := sampleBand_mem hp (show 2*(i/2)+1 < 20 by omega) hj
  rw [hd,iteratedDeriv_zero,he] at hv
  rw [hd',iteratedDeriv_one,he'] at hw
  exact jet_mem hm hv hw (listedSlope i)

private theorem low_index : ∀ i : Fin 74, listedNode i.val < 25 → i.val < 20 := by
  decide +kernel

theorem sample_enclosure (hp : Valid 0 1680 p) (hc : ∀ k : Fin 10, sampleCheck p k.val)
    (plus : Bool) (i j : FinIndex) (hi : i.1.val < 25) (hj : j.1.val ∉ coreNodes) :
    |entry (if plus then 1 else -1) i j - center (centralRows plus) i j| ≤ 1/10^15 := by
  have hi' := low_index (serial i) ((serial_correct i).1 ▸ hi)
  have hj' : 20 ≤ (serial j).val := by
    rw [(serial_correct j).1,listed_core_iff] at hj
    exact le_of_not_gt hj
  have hne : i ≠ j := by intro h; subst j; omega
  have he : 20 + ((serial j).val - 20) = (serial j).val := by omega
  have hh := hc ⟨(serial i).val/2,by omega⟩ ⟨(serial i).val%2,by omega⟩
    ⟨(serial j).val-20,by omega⟩ plus
  simp only [Nat.div_add_mod,he] at hh
  have hm : listedNode (serial i) % 36 ∈ residues := by
    rw [← (serial_correct i).1]; exact (finite_node i.1).2
  have ht := sampleJet_mem hp hi' (show (serial j).val-20 < 54 by omega) hm
  rw [he, ← (serial_correct i).1, ← (serial_correct i).2,
    ← (serial_correct j).1, ← (serial_correct j).2] at ht
  have hb : (sampleEntry p plus (serial i) ((serial j).val-20)).Mem
      (entry (if plus then 1 else -1) i j) := by
    rw [entry_noncore _ i j hj,ite_eq_right hne,zero_add]
    cases plus
    · rw [ite_eq_right (by decide : ¬ false = true),neg_one_mul]; exact RB.mem_neg ht
    · rw [ite_eq_left rfl,one_mul]; exact ht
  simpa only [Nat.cast_pow, Nat.cast_ofNat,center] using
    within_sound (by decide : 0 < 10^15) hb hh

end TriangularVortexLattices.ExactCertificates.Bounds

