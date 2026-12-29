import ExactEnergy.RepulsiveFree
import ExactCertificates.FarTarget

/-!
# Bounding the remaining jets of a finite signed combination

Only the alias residues can contribute a direct periodic jet on the
tail. The dual core wave has spectral decay at least 0.69, so all three
types of normalized column admit a common tail bound.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

open Pole

structure JetLoss (f : ℝ → ℝ) (M : ℝ) : Prop where
  diff : ∀ m : tailNodes, DifferentiableAt ℝ f m
  summable : Summable (fun m : tailNodes => profileJetNorm f m)
  total : (∑' m : tailNodes, profileJetNorm f m) ≤ M

variable {f g : ℝ → ℝ} {M N σ : ℝ}

theorem JetLoss.mono (hf : JetLoss f M) (h : M ≤ N) : JetLoss f N :=
  ⟨hf.diff,hf.summable,hf.total.trans h⟩

theorem JetLoss.add (hf : JetLoss f M) (hg : JetLoss g N) : JetLoss (f+g) (M+N) := by
  have he (m : tailNodes) :
      profileJetNorm (f+g) m ≤ profileJetNorm f m + profileJetNorm g m := by
    have hs : profileJet (f+g) m = profileJet f m + profileJet g m := by
      simp only [profileJet,nodeJet,deriv_add (hf.diff m) (hg.diff m),Pi.add_apply,
        Prod.mk_add_mk]
      congr 1 <;> ring
    change |(profileJet (f+g) m).1| + |(profileJet (f+g) m).2| ≤ _
    rw [hs,Prod.fst_add,Prod.snd_add]
    refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
    rw [add_add_add_comm]
    exact le_rfl
  have hs := hf.summable.add hg.summable
  have hs' := hs.of_nonneg_of_le (fun _ => jetNorm_nonneg _ _ _) he
  refine ⟨fun m => (hf.diff m).add (hg.diff m),hs',(hs'.tsum_le_tsum he hs).trans ?_⟩
  rw [hf.summable.tsum_add hg.summable]
  exact add_le_add hf.total hg.total

theorem JetLoss.scale (hf : JetLoss f M) (a : ℝ) : JetLoss (fun t => a*f t) (|a| * M) := by
  have he (m : tailNodes) :
      profileJetNorm (fun t => a*f t) m = |a| * profileJetNorm f m := by
    have hd : deriv (fun t => a*f t) m = a * deriv f m :=
      ((hf.diff m).hasDerivAt.const_mul a).deriv
    simp only [profileJetNorm,hd,jetNorm,nodeJet]
    rw [← mul_left_comm a _ (f m),← mul_left_comm a _ (f m),← mul_add,← mul_left_comm a,
      abs_mul a,abs_mul a,mul_add |a|]
  refine ⟨fun m => (hf.diff m).const_mul a,?_,?_⟩
  · simp_rw [he]
    exact hf.summable.mul_left _
  · simp_rw [he]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hf.total (abs_nonneg _)

theorem JetLoss.signed (hf : JetLoss f M) (hg : JetLoss g N) (hσ : |σ| = 1) :
    JetLoss (Pole.signed σ f g) (M+N) := by
  have h := hf.add (hg.scale σ)
  rw [hσ,one_mul] at h
  exact h

theorem JetLoss.sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i, JetLoss (F i) M) :
    JetLoss (fun t => ∑ i ∈ s, a i * F i t) ((∑ i ∈ s, |a i|)*M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,zero_mul]
    exact ⟨fun _ => differentiableAt_const _,by simp [profileJetNorm,jetNorm,nodeJet],
      by simp [profileJetNorm,jetNorm,nodeJet]⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi,add_mul]
    exact ((h i).scale (a i)).add ih

theorem JetLoss.of_zero (hf : ContDiff ℝ 2 f)
    (h : ∀ m : tailNodes, f m = 0 ∧ deriv f m = 0) : JetLoss f 0 := by
  have he (m : tailNodes) : profileJetNorm f m = 0 := by
    simp [profileJetNorm,jetNorm,nodeJet,(h m).1,(h m).2]
  exact ⟨fun _ => hf.differentiable (by norm_num) _,by simp [he],by simp [he]⟩

theorem JetLoss.target (hf : Far.ControlledTarget f) : JetLoss f (1/10^21) := by
  refine ⟨fun m => ?_,hf.tail.1,hf.tail.2.trans ?_⟩
  · have hm : (88:ℝ) ≤ m.val := by exact_mod_cast ((tailNodes_iff _).mp m.property).2
    exact (hf m (by linarith)).smooth.differentiableAt (by norm_num)
  · have h : Real.exp (-88) ≤ (368/1000:ℝ)^88 := by
      convert pow_le_pow_left₀ (Real.exp_pos (-1)).le
        (Real.exp_neg_one_lt_d9.le.trans (by norm_num : (0.3678794412:ℝ) ≤ 368/1000)) 88 using 1
      rw [← Real.exp_nat_mul]
      norm_num
    rw [div_le_iff₀ (by linarith [Real.exp_neg_one_lt_d9])]
    linarith only [h,Real.exp_neg_one_lt_d9]

theorem JetLoss.background (hσ : |σ| = 1) :
    JetLoss (Pole.signed σ periodicProduct backgroundDual) (2/10^21) := by
  have hd : JetLoss periodicProduct 0 := by
    apply JetLoss.of_zero (periodicProduct_smooth 2)
    intro m
    obtain ⟨hv,hd,_⟩ := periodicProduct_jets m.property.1.2
    exact ⟨hv,hd⟩
  have hdual : JetLoss backgroundDual (2*e₀) := by
    have h := tail_geometric (g := fun m : tailNodes => profileJetNorm backgroundDual m)
      (by norm_num : (0:ℝ) ≤ 7*816*18)
      (by norm_num : -(69/100:ℝ) < 0) (fun _ => jetNorm_nonneg _ _ _) (by
        intro m
        have hm : (0:ℝ) ≤ m.val := by exact_mod_cast m.property.1.1.le
        have hv := background_derivative 0 hm
        have hd := background_derivative 1 hm
        rw [iteratedDeriv_zero] at hv
        rw [iteratedDeriv_one] at hd
        exact (profileJetNorm_tail m.property _).trans (by linarith only [hv,hd]))
    exact ⟨fun _ => (background_smooth 2).differentiable (by norm_num) _,h.1,
      h.2.trans_eq (by unfold e₀; ring)⟩
  exact (hd.signed hdual hσ).mono (by linarith only [e₀_bound])

theorem JetLoss.pole (hσ : |σ| = 1) (j : Pole.Order) {n : ℤ}
    (hn : n%36 ∈ residues) (hl : n ≤ 86) :
    JetLoss (Pole.signed σ (poleColumn j n) (poleDual j n)) (2/10^21) := by
  have hd : JetLoss (poleColumn j n) 0 := by
    apply JetLoss.of_zero (poleColumn_smooth _ _ 2)
    intro m
    have h := ((tailNodes_iff _).mp m.property).2
    exact off_center j hn m.property.1.2 (by omega)
  have hdual : JetLoss (poleDual j n) e₀ :=
    ⟨fun _ => ((poleBand j n).spectrum.dual.normalized.smooth 2).differentiable (by norm_num) _,
      (pole_tail j n).1,(pole_tail j n).2⟩
  exact (hd.signed hdual hσ).mono (by linarith only [e₀_bound])

end Vortex.Repulsive
end
