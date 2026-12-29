import ExactCertificates.PoleJets

/-!
# The nonperiodic tail block of §8.2

The rows are exactly the positive interpolation nodes outside the finite
set. Injecting these into all integers starting at 88 bounds the column
sum by a geometric progression.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real

def tailNodes : Set ℤ := {m | m ∈ nodes ∧ m ∉ finiteNodes}

theorem tailNodes_iff (m : ℤ) : m ∈ tailNodes ↔ m ∈ nodes ∧ 88 ≤ m := by
  refine ⟨fun ⟨hm,hf⟩ => ⟨hm,?_⟩, fun ⟨hm,hl⟩ =>
    ⟨hm, fun hf => by have := ((mem_finiteNodes _).mp hf).2; omega⟩⟩
  rw [mem_finiteNodes] at hf
  have h₁ : ¬m ≤ 86 := fun h => hf ⟨hm,h⟩
  have h₂ : m ≠ 87 := by
    intro he
    subst m
    exact finiteNodes_check.2.2.2.1 hm.2
  omega

theorem tail_rate {m : ℤ} (hm : m ∈ tailNodes) : jetRate m = 0 := by
  have hc : ∀ n ∈ coreNodes, n < 88 := by decide +kernel
  have hn : m ∉ coreNodes := fun h => (hc m h).not_ge ((tailNodes_iff _).mp hm).2
  simp [jetRate, hn]

theorem tail_shift {m : ℤ} (hm : m ∈ tailNodes) : |jetShift m| ≤ 3 := by
  rw [jetShift, tail_rate hm, zero_sub, abs_neg]
  exact (periodicProduct_jets hm.1.2).2.2.2.2.le

def profileJetNorm (f : ℝ → ℝ) (m : ℤ) := jetNorm m (f m) (deriv f m)

theorem jetNorm_split {m : ℤ} (hm : m ∈ nodes) (v w : ℝ) :
    jetNorm m v w ≤ exp (jetRate m * m) / nodeQ (m%36) *
      (|w| + (1 + |jetShift m|)*|v|) := by
  have hq : 0 < nodeQ (m%36) := (by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hm.2)
  unfold jetNorm nodeJet
  dsimp only
  rw [abs_mul, abs_mul _ (w + _), abs_of_pos (by positivity :
    0 < exp (jetRate m * m) / nodeQ (m%36)), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := abs_add_le w (jetShift m * v)
  rw [abs_mul] at h
  linarith

theorem profileJetNorm_tail {m : ℤ} (hm : m ∈ tailNodes) (f : ℝ → ℝ) :
    profileJetNorm f m ≤ 7 * (|deriv f m| + 4 * |f m|) := by
  have hq := nodeQ_lower hm.1.2
  have hq' : 0 < nodeQ (m%36) := by linarith
  apply (jetNorm_split hm.1 _ _).trans
  rw [tail_rate hm, zero_mul, exp_zero]
  refine mul_le_mul ((div_le_iff₀ hq').mpr (by linarith)) ?_ (by positivity) (by norm_num)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [tail_shift hm]) (abs_nonneg _))

private def tailIndex (m : tailNodes) : ℕ := (m.val - 88).toNat

private theorem tailIndex_eq (m : tailNodes) : (tailIndex m : ℤ) + 88 = m.val := by
  have h := ((tailNodes_iff _).mp m.property).2
  unfold tailIndex
  omega

private theorem tailIndex_inj : Function.Injective tailIndex := by
  intro m n he
  exact Subtype.ext (by rw [← tailIndex_eq m, ← tailIndex_eq n, he])

/-- A general geometric comparison on the actual tail index set. -/
theorem tail_geometric {g : tailNodes → ℝ} {b r : ℝ}
    (hb : 0 ≤ b) (hr : r < 0) (hg : ∀ m, 0 ≤ g m)
    (h : ∀ m, g m ≤ b * exp (r * m.val)) :
    Summable g ∧ (∑' m, g m) ≤ b * exp (r*88) / (1-exp r) := by
  have h₀ := (exp_pos r).le
  have h₁ := exp_lt_one_iff.mpr hr
  have h₂ := (summable_geometric_of_lt_one h₀ h₁).mul_left (b * exp (r*88))
  have h₃ (m : tailNodes) : g m ≤ b * exp (r*88) * exp r ^ tailIndex m := by
    apply (h m).trans_eq
    have he := congrArg (Int.cast (R := ℝ)) (tailIndex_eq m)
    push_cast at he
    rw [← exp_nat_mul, mul_assoc, ← exp_add, ← he]
    congr 2
    ring
  have hs := (h₂.comp_injective tailIndex_inj).of_nonneg_of_le hg h₃
  refine ⟨hs,(hs.tsum_le_tsum_of_inj tailIndex tailIndex_inj (fun _ _ => by positivity) h₃ h₂).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one h₀ h₁, div_eq_mul_inv]

namespace Pole

def e₀ := 7*408*18*exp (-(69/100)*88) / (1-exp (-(69/100)))

theorem pole_tail (j : Order) (n : ℤ) :
    Summable (fun m : tailNodes => profileJetNorm (poleDual j n) m) ∧
      (∑' m : tailNodes, profileJetNorm (poleDual j n) m) ≤ e₀ := by
  apply tail_geometric (by norm_num : (0:ℝ) ≤ 7*408*18)
    (by norm_num : -(69/100:ℝ) < 0) (fun _ => jetNorm_nonneg _ _ _)
  intro m
  have hm : (0:ℝ) ≤ m.val := by exact_mod_cast m.property.1.1.le
  have h₀ := pole_dual_decay j n 0 hm
  have h₁ := pole_dual_decay j n 1 hm
  rw [iteratedDeriv_zero, pow_zero, one_mul] at h₀
  rw [iteratedDeriv_one, pow_one] at h₁
  exact (profileJetNorm_tail m.property _).trans (by linarith only [h₀,h₁])

theorem e₀_bound : e₀ < 1 / 10^21 := by
  have h₁ : exp (-(69/100)) < 3/5 := by
    rw [exp_neg, inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith only [add_one_le_exp (69/100)]
  have h₂ : exp (-60) ≤ (368/1000:ℝ)^60 := by
    convert pow_le_pow_left₀ (exp_pos (-1)).le
      (exp_neg_one_lt_d9.le.trans (by norm_num : (0.3678794412:ℝ) ≤ 368/1000)) 60 using 1
    rw [← exp_nat_mul]
    norm_num
  have h₃ : exp (-(69/100)*88) ≤ (368/1000:ℝ)^60 / (1+72/100) := by
    rw [show -(69/100:ℝ)*88 = -60-72/100 by ring, exp_sub]
    exact div_le_div₀ (by positivity) h₂ (by norm_num) (by linarith only [add_one_le_exp (72/100)])
  rw [e₀, div_lt_iff₀ (by linarith)]
  linarith only [h₁,h₃]

end Pole
end
end TriangularVortexLattices.ExactCertificates
