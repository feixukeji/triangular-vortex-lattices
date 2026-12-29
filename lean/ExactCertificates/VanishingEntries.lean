import ExactCertificates.Indexing

/-!
# Noncore rows and columns are close to the identity

For rows starting at node 25 the direct part is the identity, and the
transformed part has already decayed enough to enclose both signs. The
two small reciprocal factors needed near the cutoff are evaluated only
once per node, independently of the column.
-/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open BlockData Interpolation Pole Real
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000

theorem near_factor {m : ℤ} (hm : m % 36 ∈ residues)
    {D : ℕ} (hd : 0 < D) (hw : within (factorB m) 0 D) :
    exp (jetRate m * m) / nodeQ (m%36) ≤ 1 / (D : ℝ) := by
  simpa only [Int.cast_zero, zero_div, sub_zero] using
    (le_abs_self _).trans (within_sound hd (factor_mem hm) hw)

private theorem near25 : within (factorB 25) 0 12 := by decide +kernel
private theorem near27 : within (factorB 27) 0 2 := by decide +kernel
private theorem near28 : within (factorB 28) 0 2 := by decide +kernel

private theorem far_factor {m : ℤ} (hm : m ∈ nodes) (h : 29 ≤ m) :
    exp (jetRate m * m) / nodeQ (m%36) ≤ if m < 36 then 1 else 7 := by
  have hc : ∀ k ∈ coreNodes, k < 29 := by decide +kernel
  have hn : m ∉ coreNodes := fun hk => (hc m hk).not_ge h
  rw [jetRate,ite_eq_right hn,zero_mul,exp_zero]
  apply (reciprocalQ_bound hm.2).trans
  split
  · rename_i hm'
    rw [Int.emod_eq_of_lt (by omega) hm']
    simp [reciprocalQBound, show m ≠ 1 by omega, show m ≠ 3 by omega, show m ≠ 4 by omega]
  · unfold reciprocalQBound
    split_ifs <;> norm_num

theorem decay_exp {m : ℤ} {n : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hm : (n:ℝ)+d ≤ 69/100*m) :
    exp (-(69/100)*m) ≤ (368/1000:ℝ)^n / (1+d) := by
  have hx : exp (-1) ≤ 368/1000 :=
    exp_neg_one_lt_d9.le.trans (by norm_num)
  have hp := pow_le_pow_left₀ (exp_pos (-1)).le hx n
  rw [← exp_nat_mul] at hp
  refine (exp_le_exp.mpr (show -(69/100)*(m:ℝ) ≤ (n:ℝ)*(-1)-d by linarith only [hm])).trans ?_
  rw [exp_sub]
  exact div_le_div₀ (by positivity) hp (by positivity) (by linarith only [add_one_le_exp d])

theorem pole_jet_bound {m : ℤ} (hm : m ∈ nodes) (j : Order) (n : ℤ) :
    profileJetNorm (poleDual j n) m ≤
      exp (jetRate m * m) / nodeQ (m%36) * (408*19*exp (-(69/100)*m)) := by
  have hm' : (0:ℝ) ≤ m := by exact_mod_cast hm.1.le
  have h₀ := pole_dual_decay j n 0 hm'
  have h₁ := pole_dual_decay j n 1 hm'
  rw [iteratedDeriv_zero,pow_zero,one_mul] at h₀
  rw [iteratedDeriv_one,pow_one] at h₁
  have hq : 0 < nodeQ (m%36) := (by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hm.2)
  apply (jetNorm_split hm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := mul_le_mul_of_nonneg_right (jetShift_bound hm.2) (abs_nonneg (poleDual j n m))
  linarith only [h₀,h₁,h]

theorem pole_jet_far {m : ℤ} (hm : m ∈ nodes) (h : 29 ≤ m) (j : Order) (n : ℤ) :
    profileJetNorm (poleDual j n) m ≤ 1/40000 := by
  apply (pole_jet_bound hm j n).trans
  apply (mul_le_mul_of_nonneg_right (far_factor hm h) (by positivity)).trans
  split
  · have hx : (29 : ℝ) ≤ m := by exact_mod_cast h
    have he := decay_exp (m := m) (n := 20) (d := 0) le_rfl (by push_cast; linarith)
    linarith only [he]
  · rename_i h'
    have hx : (36 : ℝ) ≤ m := by exact_mod_cast le_of_not_gt h'
    have he := decay_exp (m := m) (n := 24) (d := 0) le_rfl (by push_cast; linarith)
    linarith only [he]

theorem pole_jet_small {m : ℤ} (hm : m ∈ nodes) (h : 25 ≤ m) (j : Order) (n : ℤ) :
    profileJetNorm (poleDual j n) m ≤ 1/25000 := by
  by_cases h' : 29 ≤ m
  · exact (pole_jet_far hm h' j n).trans (by norm_num)
  apply (pole_jet_bound hm j n).trans
  have hn : m ≠ 26 := by
    intro he
    subst m
    exact (by decide : (26 : ℤ) % 36 ∉ residues) hm.2
  by_cases h₀ : m = 25
  · subst m
    have hf := near_factor hm.2 (by decide) near25
    have he := decay_exp (m := 25) (n := 17) (d := 1/4) (by norm_num) (by norm_num)
    apply (mul_le_mul_of_nonneg_right hf (by positivity)).trans
    push_cast
    linarith only [he]
  · have hw : within (factorB m) 0 2 := by
      rcases (show m = 27 ∨ m = 28 by omega) with rfl|rfl
      · exact near27
      · exact near28
    have hf := near_factor hm.2 (by decide) hw
    have hx : (27:ℝ) ≤ m := by exact_mod_cast (show 27 ≤ m by omega)
    have he := decay_exp (m := m) (n := 18) (d := 63/100) (by norm_num) (by push_cast; linarith)
    apply (mul_le_mul_of_nonneg_right hf (by positivity)).trans
    push_cast
    linarith only [he]

private theorem center_table : ∀ i j : Fin 74, 20 ≤ i.val → 20 ≤ j.val → ∀ plus : Bool,
    |(if i.val = j.val then scale else 0) - val (centralRows plus) i.val j.val| * 100000 ≤ scale := by
  decide +kernel

private theorem center_estimate (plus : Bool) (i j : FinIndex)
    (hi : i.1.val ∉ coreNodes) (hj : j.1.val ∉ coreNodes) :
    |(if i = j then (1:ℝ) else 0) - center (centralRows plus) i j| ≤ 1/100000 := by
  have hs (k : FinIndex) (h : k.1.val ∉ coreNodes) : 20 ≤ (serial k).val := by
    rw [(serial_correct k).1, listed_core_iff] at h
    exact le_of_not_gt h
  have hh := Int.cast_le (R := ℝ) |>.mpr (center_table (serial i) (serial j) (hs i hi) (hs j hj) plus)
  simp only [Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_zero,
    Fin.val_inj,serial.injective.eq_iff] at hh
  have hp : (0:ℝ) < scale := by norm_num [scale]
  rw [center,le_div_iff₀ (by norm_num : (0:ℝ) < 100000),
    ← mul_le_mul_iff_left₀ hp, one_mul, mul_right_comm, ← abs_of_pos hp, ← abs_mul]
  rw [abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne',ite_mul,one_mul,zero_mul]
  exact hh

theorem entry_noncore (σ : ℝ) (i j : FinIndex) (hj : j.1.val ∉ coreNodes) :
    entry σ i j = (if i = j then 1 else 0) +
      σ * coordinate (poleDual (order j.2) j.1) i.1 i.2 := by
  unfold entry coordinate
  rw [noncore_jet σ _ _ (finite_node j.1) hj (finite_node i.1)]
  rcases i with ⟨m,b⟩
  rcases j with ⟨n,c⟩
  by_cases he : m = n
  · subst n
    cases b <;> cases c <;> simp [project,order,Order.unit]
  · have hv : m.val ≠ n.val := fun hh => he (Subtype.ext hh)
    cases b <;> cases c <;> simp [project,he,hv]

theorem vanishing_enclosure (plus : Bool) (i j : FinIndex)
    (hi : 25 ≤ i.1.val) (hj : j.1.val ∉ coreNodes) :
    |entry (if plus then 1 else -1) i j - center (centralRows plus) i j| ≤ 1/20000 := by
  have hc : ∀ m ∈ coreNodes, m < 25 := by decide +kernel
  have hh := center_estimate plus i j (fun h => (hc _ h).not_ge hi) hj
  let f := poleDual (order j.2) j.1
  have he : |coordinate f i.1 i.2| ≤ 1/25000 := by
    apply le_trans _ (pole_jet_small (finite_node i.1) hi (order j.2) j.1)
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
