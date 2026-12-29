import ExactEnergy.RepulsiveBudget

/-!
# Derivative costs of individual Fourier terms on the ray from 66

A damped periodic term or a transformed nonperiodic term costs at most
10⁻¹⁰ per coefficient. The direct nonperiodic terms kept outside the
rational bracket cost 160 per coefficient.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

open Pole

structure Curvature (f : ℝ → ℝ) (L : ℝ) : Prop where
  smooth : ∀ t, 66 ≤ t → ContDiffAt ℝ 2 f t
  bound : ∀ t, 66 ≤ t → |iteratedDeriv 2 f t| / 2 ≤ L

variable {f g : ℝ → ℝ} {L K σ : ℝ}

lemma Curvature.mono (hf : Curvature f L) (h : L ≤ K) : Curvature f K :=
  ⟨hf.smooth,fun t ht => (hf.bound t ht).trans h⟩

lemma Curvature.add (hf : Curvature f L) (hg : Curvature g K) :
    Curvature (f+g) (L+K) := by
  refine ⟨fun t ht => (hf.smooth t ht).add (hg.smooth t ht),fun t ht => ?_⟩
  rw [iteratedDeriv_add (hf.smooth t ht) (hg.smooth t ht)]
  linarith only [abs_add_le (iteratedDeriv 2 f t) (iteratedDeriv 2 g t),
    hf.bound t ht,hg.bound t ht]

lemma Curvature.scale (hf : Curvature f L) (a : ℝ) :
    Curvature (fun t => a*f t) (|a| * L) := by
  refine ⟨fun t ht => contDiffAt_const.mul (hf.smooth t ht),fun t ht => ?_⟩
  rw [iteratedDeriv_const_mul_field,abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hf.bound t ht) (abs_nonneg _)

lemma Curvature.half (hf : Curvature f L) (hg : Curvature g L) (hσ : |σ| = 1) :
    Curvature (half σ f g) L := by
  have h := (hf.add (hg.scale σ)).scale (1/2)
  rw [hσ,abs_of_pos (by norm_num : (0:ℝ)<1/2),show (1:ℝ)/2 * (L + 1 * L) = L by ring] at h
  exact h

lemma Curvature.sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (a M : ι → ℝ)
    (h : ∀ i, Curvature (F i) (M i)) :
    Curvature (fun t => ∑ i ∈ s, a i * F i t) (∑ i ∈ s, |a i| * M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ => contDiffAt_const,fun _ _ => by simp⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((h i).scale (a i)).add ih

lemma Curvature.congr (hf : Curvature f L) (h : ∀ t, 57 < t → f t = g t) :
    Curvature g L := by
  have he (t : ℝ) (ht : 66 ≤ t) : g =ᶠ[nhds t] f :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds (show 57 < t by linarith))
      (fun x hx => (h x hx).symm)
  refine ⟨fun t ht => (hf.smooth t ht).congr_of_eventuallyEq (he t ht),fun t ht => ?_⟩
  rw [(he t ht).iteratedDeriv_eq 2]
  exact hf.bound t ht

private lemma exp40 {t : ℝ} (ht : 66 ≤ t) {x : ℝ} (hx : 31/50 ≤ x) :
    Real.exp (-x*t) ≤ 1/10^17 := by
  have h : Real.exp (-40) ≤ (368/1000:ℝ)^40 := by
    convert pow_le_pow_left₀ (Real.exp_pos (-1)).le
      (Real.exp_neg_one_lt_d9.le.trans (by norm_num : (0.3678794412:ℝ) ≤ 368/1000)) 40 using 1
    rw [← Real.exp_nat_mul]
    norm_num
  exact (Real.exp_le_exp.mpr (show -x*t ≤ -40 by nlinarith)).trans (h.trans (by norm_num))

theorem Curvature.target (hg : Far.ControlledTarget g) : Curvature g (1/10^10) := by
  refine ⟨fun t ht => (hg t ht).smooth,fun t ht => (hg.curvature ht).trans ?_⟩
  have h := exp40 le_rfl (by norm_num : (31:ℝ)/50 ≤ 1)
  rw [neg_one_mul] at h
  linarith only [h]

theorem Curvature.background (hσ : |σ| = 1) :
    Curvature (fun t => σ*backgroundDual t) (1/10^10) := by
  have h : Curvature backgroundDual (1/10^10) :=
    ⟨fun _ _ => (background_smooth 2).contDiffAt,fun t ht => by
      linarith only [background_derivative 2 (show 0 ≤ t by linarith),
        exp40 ht (by norm_num : (31:ℝ)/50 ≤ 69/100)]⟩
  exact (h.scale σ).mono (by rw [hσ,one_mul])

theorem Curvature.poleDual (hσ : |σ| = 1) (j : Pole.Order) (n : ℤ) :
    Curvature (fun t => σ * Pole.poleDual j n t) (1/10^10) := by
  have h : Curvature (Pole.poleDual j n) (1/10^10) :=
    ⟨fun _ _ => ((poleBand j n).spectrum.dual.normalized.smooth 2).contDiffAt,fun t ht => by
      linarith only [pole_dual_decay j n 2 (show 0 ≤ t by linarith),
        exp40 ht (by norm_num : (31:ℝ)/50 ≤ 69/100)]⟩
  exact (h.scale σ).mono (by rw [hσ,one_mul])

theorem Curvature.pole (hσ : |σ| = 1) (j : Pole.Order) (n : ℤ) :
    Curvature (signed σ (poleColumn j n) (Pole.poleDual j n)) (160+1/10^10) := by
  have h : Curvature (poleColumn j n) 160 := by
    refine ⟨fun _ _ => (poleColumn_smooth _ _ 2).contDiffAt,fun t ht => ?_⟩
    have h := ((poleBand j n).direct_derivative 2 (show 0 ≤ t by linarith)).trans
      (pole_second j n)
    exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  exact h.add (Curvature.poleDual hσ j n)

theorem Curvature.core {ι : Type*} [Fintype ι] (hσ : |σ| = 1)
    (E : Expansion ι) (hm : E.mass ≤ 120) :
    Curvature (signed σ E.coreDirect E.coreDual) (1/10^10) := by
  have hd : Curvature E.coreDirect (1/10^11) :=
    ⟨fun _ _ => (E.core_smooth 2).1.contDiffAt,fun t ht => by
      linarith only [E.core_direct_bound hm 2 (show 0 ≤ t by linarith),exp40 ht le_rfl]⟩
  have hu : Curvature E.coreDual (1/10^11) :=
    ⟨fun _ _ => (E.core_smooth 2).2.contDiffAt,fun t ht => by
      linarith only [E.core_dual_bound hm 2 (show 0 ≤ t by linarith),exp40 ht le_rfl]⟩
  exact (hd.add (hu.scale σ)).mono (by rw [hσ]; norm_num)

theorem Curvature.periodic (hσ : |σ| = 1) (j : Pole.Order) (n : ℤ) :
    Curvature (signed σ (periodicDirect j n) (periodicDual j n)) (1/10^10) := by
  cases j
  · exact Curvature.core hσ _ (simple_mass_le n)
  · exact Curvature.core hσ _ (double_mass_le n)

end Vortex.Repulsive
end
