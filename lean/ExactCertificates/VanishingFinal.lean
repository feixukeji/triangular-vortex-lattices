import ExactCertificates.VanishingEntries

/-! # A finer enclosure for the last rows of the noncore block -/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open BlockData Interpolation Pole Real
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000

private theorem long61 : within (factorB 61) 0 12 := by decide +kernel
private theorem long63 : within (factorB 63) 0 2 := by decide +kernel
private theorem long64 : within (factorB 64) 0 2 := by decide +kernel

theorem pole_jet_final {m : ℤ} (hm : m ∈ nodes) (h : 61 ≤ m) (j : Order) (n : ℤ) :
    profileJetNorm (poleDual j n) m ≤ 9/10^16 := by
  apply (pole_jet_bound hm j n).trans
  by_cases hh : 67 ≤ m
  · have hc : ∀ k ∈ coreNodes, k < 67 := by decide +kernel
    have hn : m ∉ coreNodes := fun hk => (hc m hk).not_ge hh
    have hx : (67 : ℝ) ≤ m := by exact_mod_cast hh
    have he := decay_exp (m := m) (n := 46) (d := 0) le_rfl (by push_cast; linarith)
    have hq := nodeQ_lower hm.2
    rw [jetRate,ite_eq_right hn,zero_mul,exp_zero]
    have hp : 1 / nodeQ (m%36) ≤ 7 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
    linarith only [he]
  have ht : ∀ k ∈ Finset.Icc (61:ℤ) 66, k % 36 ∈ residues → k = 61 ∨ k = 63 ∨ k = 64 := by
    decide +kernel
  rcases ht m (Finset.mem_Icc.mpr ⟨h,by omega⟩) hm.2 with rfl|h'
  · have hf := near_factor hm.2 (by decide) long61
    have he := decay_exp (m := 61) (n := 42) (d := 0) le_rfl (by norm_num)
    apply (mul_le_mul_of_nonneg_right hf (by positivity)).trans
    push_cast
    linarith only [he]
  · have hw : within (factorB m) 0 2 := by
      rcases h' with rfl|rfl
      · exact long63
      · exact long64
    have hf := near_factor hm.2 (by decide) hw
    have hx : (63:ℝ) ≤ m := by exact_mod_cast (show 63 ≤ m by omega)
    have he := decay_exp (m := m) (n := 43) (d := 0) le_rfl (by push_cast; linarith)
    apply (mul_le_mul_of_nonneg_right hf (by positivity)).trans
    push_cast
    linarith only [he]

private theorem final_table : ∀ i j : Fin 74, 61 ≤ listedNode i.val → 20 ≤ j.val → ∀ plus : Bool,
    |(if i.val = j.val then scale else 0) - val (centralRows plus) i.val j.val| * 10^16 ≤ scale := by
  decide +kernel

private theorem center_final (plus : Bool) (i j : FinIndex)
    (hi : 61 ≤ i.1.val) (hj : j.1.val ∉ coreNodes) :
    |(if i = j then (1:ℝ) else 0) - center (centralRows plus) i j| ≤ 1/10^16 := by
  rw [(serial_correct i).1] at hi
  rw [(serial_correct j).1, listed_core_iff] at hj
  have hh := Int.cast_le (R := ℝ) |>.mpr
    (final_table (serial i) (serial j) hi (le_of_not_gt hj) plus)
  simp only [Int.cast_mul,Int.cast_abs,Int.cast_sub,Int.cast_ite,Int.cast_pow,Int.cast_ofNat,
    Int.cast_zero, Fin.val_inj,serial.injective.eq_iff] at hh
  have hp : (0:ℝ) < scale := by norm_num [scale]
  rw [center,le_div_iff₀ (by norm_num : (0:ℝ) < 10^16),
    ← mul_le_mul_iff_left₀ hp, one_mul, mul_right_comm, ← abs_of_pos hp, ← abs_mul]
  rw [abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne',ite_mul,one_mul,zero_mul]
  exact hh

theorem vanishing_enclosure15 (plus : Bool) (i j : FinIndex)
    (hi : 61 ≤ i.1.val) (hj : j.1.val ∉ coreNodes) :
    |entry (if plus then 1 else -1) i j - center (centralRows plus) i j| ≤ 1/10^15 := by
  have hh := center_final plus i j hi hj
  let f := poleDual (order j.2) j.1
  have he : |coordinate f i.1 i.2| ≤ 9/10^16 := by
    apply le_trans _ (pole_jet_final (finite_node i.1) hi (order j.2) j.1)
    change |project (profileJet f _) i.2| ≤
      |(profileJet f i.1).1| + |(profileJet f i.1).2|
    unfold project
    split
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · exact le_add_of_nonneg_right (abs_nonneg _)
  have hs : |if plus then (1:ℝ) else -1| = 1 := by cases plus <;> simp
  rw [entry_noncore _ i j hj,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  rw [abs_mul,hs,one_mul]
  exact (add_le_add hh he).trans (by norm_num)

end TriangularVortexLattices.ExactCertificates.Bounds
