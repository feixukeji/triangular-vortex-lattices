import ExactEnergy.RepulsiveJetLoss

/-!
# Sharpened bounds on the periodic tail

The normalized periodic direct column at a remote jet contributes just
the alias entry. For the dual column one can use the same 0.69 damping
as for nonperiodic columns.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

open Pole
attribute [local instance] Expansion.finiteMeasure Expansion.finiteSingleton

lemma aliasJet_bound (j : Pole.Order) {m : ℤ} (hm : m ∈ tailNodes) :
    |(aliasJet j m).1| + |(aliasJet j m).2| ≤ 2 * Real.exp (-(31/50)*m) := by
  have ht : (0:ℝ) ≤ m := by exact_mod_cast hm.1.1.le
  have h₁ : 31/50 ≤ coreRate₀ := by
    unfold coreRate₀ H Spectrum.h
    linarith [Real.pi_gt_d4]
  have h₂ : coreRate₀ ≤ 1 := by
    unfold coreRate₀ H Spectrum.h
    linarith [Real.pi_lt_d4]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h₁) ht)
  cases j
  · simp only [aliasJet,tail_rate hm,zero_sub,abs_zero,zero_add,abs_of_pos (Real.exp_pos _)]
    linarith only [he,Real.exp_pos (-coreRate₀*m)]
  · simp only [aliasJet,tail_rate hm,zero_sub,abs_mul,abs_neg,
      abs_of_pos (Real.exp_pos _),abs_of_nonneg (by linarith : 0 ≤ coreRate₀)]
    linarith only [he,mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-coreRate₀*m)).le]

theorem JetLoss.periodicDirect (j : Pole.Order) {n : ℤ} (hn : n%36 ∈ residues) :
    JetLoss (Pole.periodicDirect j n) (1/10^21) := by
  have h := tail_geometric (g := fun m : tailNodes => profileJetNorm (Pole.periodicDirect j n) m)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : -(31/50:ℝ) < 0)
    (fun _ => jetNorm_nonneg _ _ _) (by
      intro m
      change |(profileJet (Pole.periodicDirect j n) m).1| +
        |(profileJet (Pole.periodicDirect j n) m).2| ≤ _
      rw [periodic_jet j hn m.property.1.2]
      split
      · exact aliasJet_bound _ m.property
      · simp only [Prod.fst_zero,Prod.snd_zero,abs_zero,zero_add]; positivity)
  refine ⟨fun _ => (periodic_smooth j n 2).1.differentiable (by norm_num) _,h.1,h.2.trans ?_⟩
  have h₁ : Real.exp (-(31/50)) < 5/8 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith only [Real.add_one_le_exp (31/50)]
  have h₂ : Real.exp (-54) ≤ (368/1000:ℝ)^54 := by
    convert pow_le_pow_left₀ (Real.exp_pos (-1)).le
      (Real.exp_neg_one_lt_d9.le.trans (by norm_num : (0.3678794412:ℝ) ≤ 368/1000)) 54 using 1
    rw [← Real.exp_nat_mul]
    norm_num
  have h₃ := (Real.exp_le_exp.mpr (show -(31/50:ℝ)*88 ≤ -54 by norm_num)).trans h₂
  rw [div_le_iff₀ (by linarith)]
  linarith only [h₁,h₃]

open Spectrum in
lemma core_dual_rate_bound {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 15/18) :
    (rate (coreWidth y)⁻¹).re ≤ -(69/100) := by
  have he : (coreWidth y)⁻¹.re / Spectrum.beta = H / (3/4 * (H^2+y^2)) := by
    rw [Complex.inv_re, coreWidth_re, coreWidth_normSq]
    have hb := Spectrum.beta_pos
    field_simp
  have hH : 0 < H := by norm_num [H]
  have hl : H / (3/4 * (H^2 + (15/18)^2)) ≤ H / (3/4 * (H^2 + y^2)) :=
    div_le_div_of_nonneg_left hH.le (by positivity)
      (by linarith only [pow_le_pow_left₀ hy hy' 2])
  rw [rate_re, he]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hl h) Real.pi_pos.le).trans ?_
  unfold H h
  linarith only [Real.pi_gt_d6]

theorem core_dual_derivative {ι : Type*} [Fintype ι] (E : Expansion ι) (hm : E.mass ≤ 120)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv k E.coreDual t| ≤ 10^k * 264 * Real.exp (-(69/100)*t) := by
  apply (E.coreSpectrum.dual.normalized.derivative_bound k
    (fun i => core_dual_rate_bound (E.nonneg i) (E.upper i)) ht).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply (E.coreSpectrum.dual.normalized.absMoment_bound k).trans
  rw [Spectrum.normalized_mass]
  have hd := E.coreSpectrum.dual_mass
  rw [E.coreSpectrum_mass] at hd
  have hm' : E.coreSpectrum.dual.mass ≤ 264 :=
    hd.trans ((mul_le_mul coreAmplitude hm
      (E.coreSpectrum_mass ▸ E.coreSpectrum.mass_nonneg) (by norm_num)).trans (by norm_num))
  exact mul_le_mul (pow_le_pow_left₀ E.coreSpectrum.dual.normalized.nonneg coreDual_rate k)
    hm' E.coreSpectrum.dual.mass_nonneg (by positivity)

theorem JetLoss.core {ι : Type*} [Fintype ι] (E : Expansion ι) (hm : E.mass ≤ 120) :
    JetLoss E.coreDual (1/10^21) := by
  have h := tail_geometric (g := fun m : tailNodes => profileJetNorm E.coreDual m)
    (by norm_num : (0:ℝ) ≤ 7*408*18) (by norm_num : -(69/100:ℝ) < 0)
    (fun _ => jetNorm_nonneg _ _ _) (by
      intro m
      have ht : (0:ℝ) ≤ m.val := by exact_mod_cast m.property.1.1.le
      have hv := core_dual_derivative E hm 0 ht
      have hd := core_dual_derivative E hm 1 ht
      rw [iteratedDeriv_zero] at hv
      rw [iteratedDeriv_one] at hd
      exact (profileJetNorm_tail m.property _).trans (by
        linarith only [hv,hd,Real.exp_pos (-(69/100)*m.val)]))
  exact ⟨fun _ => (E.core_smooth 2).2.differentiable (by norm_num) _,h.1,h.2.trans e₀_bound.le⟩

theorem JetLoss.periodic {σ : ℝ} (hσ : |σ| = 1) (j : Pole.Order)
    {n : ℤ} (hn : n%36 ∈ residues) :
    JetLoss (Pole.signed σ (Pole.periodicDirect j n) (periodicDual j n)) (2/10^21) := by
  have hd : JetLoss (periodicDual j n) (1/10^21) := by
    cases j
    · exact JetLoss.core _ (simple_mass_le n)
    · exact JetLoss.core _ (double_mass_le n)
  exact ((JetLoss.periodicDirect j hn).signed hd hσ).mono (by norm_num)

theorem JetLoss.column {σ : ℝ} (hσ : |σ| = 1) (i : FinIndex) :
    JetLoss (Interpolation.column σ i.1 i.2) (2/10^21) := by
  have hn := (mem_finiteNodes i.1).mp i.1.property
  unfold Interpolation.column direct dual
  split_ifs
  · exact JetLoss.periodic hσ _ hn.1.2
  · exact JetLoss.pole hσ _ hn.1.2 hn.2

end Vortex.Repulsive
end
