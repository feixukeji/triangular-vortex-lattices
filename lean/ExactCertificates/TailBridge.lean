import ExactCertificates.TailTable
import ExactCertificates.TruncatedSamples
import ExactCertificates.SampleSound
import ExactCertificates.VanishingEntries

/-!
# From the two packed sums to the large-node matrix entries

The packed rows are indexed locally by 0 to 29. A pair represents
the value and first derivative at a single node, respectively.
-/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Pole Interpolation BlockData
set_option maxHeartbeats 950000
set_option maxRecDepth 6500

def tailValue (p : TailData) (i j : ℕ) : RB :=
  (packedB (if i < 20 then p.1 else p.2) 448 (i%20) j).widen tailRadius

private theorem tail_range : ∀ i : Fin 30,
    25 ≤ position (20+i.val) ∧ position (20+i.val) ≤ 85 := by decide +kernel

private theorem tail_freq : ∀ j : Fin 54, freq j.val ≤ 85 := by decide +kernel

private theorem tail_sum_mem {p : TailData} (hp : TailValid 0 448 p)
    (last : Bool) (i j : ℕ) (hi : i < 20) (hj : j < 54) (ha : ¬ (last ∧ 10 ≤ i)) :
    (packedB (if last then p.2 else p.1) 448 i j).Mem
      (∑ s ∈ Finset.range 448, waveTerm (1232+s) (tailBase last + i) *
        densityTerm (1232+s) j).re := by
  have he : (if last then p.2 else p.1) = tailBlock 0 448 last := by
    rw [hp.2,tailContribution]
    cases last <;> rfl
  unfold tailBlock at he
  simp only [Nat.zero_add] at he
  have hb (s : ℕ) (hs : s < 448) : goodTail s := by
    simpa only [Nat.zero_add] using hp.1 ⟨s,hs⟩
  have hx := packedB_mem (tailW last) tailG (tailX last) (fun s => densityTerm (1232+s))
    (tailW_mem last) tailG_mem he (by decide) hi hj (fun s hs =>
      ⟨fun k hk => (hb _ hs).1 last ⟨_,hk⟩,fun k hk => (hb _ hs).2 ⟨_,hk⟩⟩)
  simpa only [tailX, ite_eq_right ha] using hx

theorem tailValue_mem {p : TailData} (hp : TailValid 0 448 p)
    (i j : ℕ) (hi : i < 30) (hj : j < 54) :
    (tailValue p i j).Mem (iteratedDeriv (derivNo (20+i)) (poleDual (which j) (freq j))
      (position (20+i))) := by
  have h := tail_range ⟨i,hi⟩
  refine RB.mem_widen _ ?_
    (samples_truncated_scaled _ _ h.1 h.2 (tail_freq ⟨j,hj⟩))
  split
  · rw [Nat.mod_eq_of_lt (by assumption)]
    exact tail_sum_mem hp false i j (by assumption) hj (by simp)
  · have hx := tail_sum_mem hp true (i%20) j (by omega) hj (by omega)
    rw [show tailBase true + i%20 = 20+i by simp only [tailBase,ite_true]; omega] at hx
    exact hx

def tailDual (p : TailData) (i j : ℕ) : RB :=
  let even := 2*(i/2)
  jetB (listedNode (20+i)) (tailValue p even j) (tailValue p (even+1) j) (listedSlope (20+i))

def tailEntry (p : TailData) (plus : Bool) (i j : ℕ) : RB :=
  let d := if i = j then RB.ofInt 1 else RB.zero
  if plus then d.add (tailDual p i j) else d.sub (tailDual p i j)

private theorem local_rows : ∀ i : Fin 30,
    listedNode (20+i.val) % 36 ∈ residues ∧
    (position (20+(2*(i.val/2))) : ℤ) = listedNode (20+i.val) ∧
    (position (20+(2*(i.val/2)+1)) : ℤ) = listedNode (20+i.val) ∧
    derivNo (20+(2*(i.val/2))) = 0 ∧ derivNo (20+(2*(i.val/2)+1)) = 1 := by
  decide +kernel

private theorem local_cols : ∀ j : Fin 54, (freq j.val : ℤ) = listedNode (20+j.val) := by
  decide +kernel

theorem tailDual_mem {p : TailData} (hp : TailValid 0 448 p)
    (i j : ℕ) (hi : i < 30) (hj : j < 54) :
    (tailDual p i j).Mem (coordinate (poleDual (order (listedSlope (20+j))) (listedNode (20+j)))
      (listedNode (20+i)) (listedSlope (20+i))) := by
  have hv := tailValue_mem hp (2*(i/2)) j (by omega) hj
  have hd := tailValue_mem hp (2*(i/2)+1) j (by omega) hj
  obtain ⟨hm,hv₀,hd₀,hv₁,hd₁⟩ := local_rows ⟨i,hi⟩
  have hj₀ := local_cols ⟨j,hj⟩
  dsimp only at hm hv₀ hd₀ hv₁ hd₁ hj₀
  rw [hv₁,iteratedDeriv_zero,hj₀,← Int.cast_natCast,hv₀] at hv
  rw [hd₁,iteratedDeriv_one,hj₀,← Int.cast_natCast,hd₀] at hd
  exact jet_mem hm hv hd _

def tailGood (p : TailData) (r : ℕ) : Prop :=
  ∀ c : Fin 54, ∀ plus : Bool,
    within (tailEntry p plus r c.val) (val (centralRows plus) (20+r) (20+c.val)) (10^15)

instance (p : TailData) (r : ℕ) : Decidable (tailGood p r) := by unfold tailGood; infer_instance

private theorem serial_range : ∀ i : Fin 74,
    25 ≤ listedNode i.val → listedNode i.val < 61 → 20 ≤ i.val ∧ i.val < 50 := by
  decide +kernel

private theorem tailEntry_mem {p : TailData} (hp : TailValid 0 448 p)
    (plus : Bool) (i j : FinIndex) (hj : j.1.val ∉ coreNodes)
    (r c : ℕ) (hr : r < 30) (hc : c < 54)
    (hi' : (serial i).val = 20+r) (hj' : (serial j).val = 20+c) :
    (tailEntry p plus r c).Mem (entry (if plus then 1 else -1) i j) := by
  have he : i = j ↔ r = c := by
    rw [←serial.injective.eq_iff, ← Fin.val_inj, hi', hj']
    omega
  have idm : (if r = c then RB.ofInt 1 else RB.zero).Mem (if r = c then 1 else 0) := by
    split
    · simpa using RB.mem_ofInt 1
    · exact RB.mem_zero
  simp only [entry_noncore _ i j hj,he, (serial_correct i).1, (serial_correct j).1,
    (serial_correct i).2, (serial_correct j).2, hi', hj']
  have hd := tailDual_mem hp r c hr hc
  cases plus
  · simp only [Bool.false_eq_true, ite_false, neg_one_mul, ← sub_eq_add_neg]
    exact RB.mem_sub idm hd
  · simp only [ite_true, one_mul]
    exact RB.mem_add idm hd

theorem tail_enclosure_of_checks {p : TailData} (hp : TailValid 0 448 p)
    (hw : ∀ r : Fin 30, tailGood p r.val) (plus : Bool) (i j : FinIndex)
    (h₀ : 25 ≤ i.1.val) (h₁ : i.1.val < 61) (hj : j.1.val ∉ coreNodes) :
    |entry (if plus then 1 else -1) i j - center (centralRows plus) i j| ≤ 1/10^15 := by
  rw [(serial_correct i).1] at h₀ h₁
  obtain ⟨hl,hu⟩ := serial_range (serial i) h₀ h₁
  have hj₀ := hj
  rw [(serial_correct j).1, listed_core_iff] at hj₀
  let r := (serial i).val - 20
  let c := (serial j).val - 20
  have hr : r < 30 := by unfold r; omega
  have hc : c < 54 := by unfold c; omega
  have hi' : (serial i).val = 20+r := by unfold r; omega
  have hj' : (serial j).val = 20+c := by unfold c; omega
  have he := tailEntry_mem hp plus i j hj r c hr hc hi' hj'
  have hh := within_sound (by decide : 0 < 10^15) he (hw ⟨r,hr⟩ ⟨c,hc⟩ plus)
  unfold center
  rw [hi',hj']
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh

end TriangularVortexLattices.ExactCertificates.Bounds

