import ExactCertificates.PeriodicSpectrum

/-!
# Remote column sums for the periodic unknowns

The estimates apply before taking the signed combination, so they
hold for both Fourier signs simultaneously.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real

namespace Pole

def c₀ := 32592 * exp (-(31/50)*88) / (1-exp (-(31/50)))

theorem c₀_bound : c₀ < 5 / 10^19 := by
  have h₁ : exp (-(31/50)) < 5/8 := by
    rw [exp_neg, inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith only [add_one_le_exp (31/50)]
  have h₂ : exp (-54) ≤ (368/1000:ℝ)^54 := by
    convert pow_le_pow_left₀ (exp_pos (-1)).le
      (exp_neg_one_lt_d9.le.trans (by norm_num : (0.3678794412:ℝ) ≤ 368/1000)) 54 using 1
    rw [← exp_nat_mul]
    norm_num
  have h₃ := (exp_le_exp.mpr (show -(31/50:ℝ)*88 ≤ -54 by norm_num)).trans h₂
  rw [c₀, div_lt_iff₀ (by linarith)]
  linarith only [h₁,h₃]

theorem Expansion.core_tail {ι : Type*} [Fintype ι] (E : Expansion ι) (hm : E.mass ≤ 120) :
    Summable (fun m : tailNodes => profileJetNorm E.coreDirect m + profileJetNorm E.coreDual m) ∧
      (∑' m : tailNodes, (profileJetNorm E.coreDirect m + profileJetNorm E.coreDual m)) ≤ c₀ := by
  apply tail_geometric (by norm_num : (0:ℝ) ≤ 32592) (by norm_num : -(31/50:ℝ) < 0)
    (fun _ => add_nonneg (jetNorm_nonneg _ _ _) (jetNorm_nonneg _ _ _))
  intro m
  have ht : (0:ℝ) ≤ m.val := by exact_mod_cast m.property.1.1.le
  have hv := E.core_direct_bound hm 0 ht
  have hd := E.core_direct_bound hm 1 ht
  have hv' := E.core_dual_bound hm 0 ht
  have hd' := E.core_dual_bound hm 1 ht
  rw [iteratedDeriv_zero, pow_zero, one_mul] at hv hv'
  rw [iteratedDeriv_one, pow_one] at hd hd'
  apply (add_le_add (profileJetNorm_tail m.property _) (profileJetNorm_tail m.property _)).trans
  linarith only [hv,hd,hv',hd']

set_option maxHeartbeats 1000000 in
theorem periodic_tail (j : Order) (n : ℤ) :
    Summable (fun m : tailNodes =>
      profileJetNorm (periodicDirect j n) m + profileJetNorm (periodicDual j n) m) ∧
      (∑' m : tailNodes, (profileJetNorm (periodicDirect j n) m +
        profileJetNorm (periodicDual j n) m)) ≤ c₀ := by
  cases j
  · exact (simpleExpansion n).core_tail (simple_mass_le n)
  · exact (doubleExpansion n).core_tail (double_mass_le n)

section
attribute [local instance] Expansion.finiteMeasure Expansion.finiteSingleton

theorem Expansion.core_smooth {ι : Type*} [Fintype ι] (E : Expansion ι) (k : ℕ) :
    ContDiff ℝ k E.coreDirect ∧ ContDiff ℝ k E.coreDual :=
  ⟨E.coreSpectrum.normalized.smooth k, E.coreSpectrum.dual.normalized.smooth k⟩

theorem Expansion.value_smooth {ι : Type*} [Fintype ι] (E : Expansion ι) (k : ℕ) :
    ContDiff ℝ k E.value := by
  have he : E.value = fun t => exp (π*(H-Spectrum.h)*t) * E.coreDirect t := by
    funext t
    rw [E.direct_eq, ← mul_assoc, ← exp_add, neg_mul, neg_mul, add_neg_cancel, exp_zero, one_mul]
  rw [he]
  exact ContDiff.mul (by fun_prop) (E.core_smooth k).1

end

set_option maxHeartbeats 1000000 in
theorem periodic_smooth (j : Order) (n : ℤ) (k : ℕ) :
    ContDiff ℝ k (periodicDirect j n) ∧ ContDiff ℝ k (periodicDual j n) := by
  cases j
  · exact (simpleExpansion n).core_smooth k
  · exact (doubleExpansion n).core_smooth k

def signed (σ : ℝ) (f g : ℝ → ℝ) (t : ℝ) := f t + σ * g t

theorem profileJet_signed {σ : ℝ} {f g : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (m : ℤ) :
    profileJet (signed σ f g) m = profileJet f m + σ • profileJet g m := by
  have hd : deriv (signed σ f g) m = deriv f m + σ * deriv g m :=
    ((hf _).hasDerivAt.add ((hg _).hasDerivAt.const_mul σ)).deriv
  simp only [profileJet, hd, nodeJet, signed, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  congr 1 <;> ring

theorem profileJetNorm_signed {σ : ℝ} (hσ : |σ| = 1) {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (m : ℤ) :
    profileJetNorm (signed σ f g) m ≤ profileJetNorm f m + profileJetNorm g m := by
  change |(profileJet (signed σ f g) m).1| + |(profileJet (signed σ f g) m).2| ≤
    (|(profileJet f m).1| + |(profileJet f m).2|) + (|(profileJet g m).1| + |(profileJet g m).2|)
  rw [profileJet_signed hf hg]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
  rw [abs_mul, abs_mul, hσ, one_mul, one_mul]
  exact le_of_eq (by ring)

theorem periodic_signed_tail {σ : ℝ} (hσ : |σ| = 1) (j : Order) (n : ℤ) :
    let f := signed σ (periodicDirect j n) (periodicDual j n)
    Summable (fun m : tailNodes => profileJetNorm f m) ∧
      (∑' m : tailNodes, profileJetNorm f m) < 5/10^19 := by
  obtain ⟨hs,hu⟩ := periodic_tail j n
  obtain ⟨hd,hg⟩ := periodic_smooth j n 1
  have h (m : tailNodes) := profileJetNorm_signed hσ (hd.differentiable (by simp))
    (hg.differentiable (by simp)) m.val
  have hs' := hs.of_nonneg_of_le (fun _ => jetNorm_nonneg _ _ _) h
  exact ⟨hs', (hs'.tsum_le_tsum h hs).trans_lt (hu.trans_lt c₀_bound)⟩

end Pole
end
end TriangularVortexLattices.ExactCertificates
