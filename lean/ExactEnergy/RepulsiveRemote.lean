import ExactEnergy.RepulsiveKept

/-!
# Uniform far-region control from finite coefficient sums

Two finite norms suffice for curvature and tail interpolation. The second
counts only the direct nonperiodic columns beyond the rational bracket.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

open Pole
variable {σ : ℝ} {g : ℝ → ℝ}

def beyond (i : FinIndex) : ℝ := if 57 < i.1.val then 1 else 0

def remoteMass (x : Coeff FinIndex) := ∑ i : FinIndex, |x i| * beyond i

structure SizeBounds (b : Free) (x : Coeff FinIndex) : Prop where
  mass : b.mass + ‖x‖ ≤ 500
  remote : remoteMass x ≤ 1/10^9

theorem free_curvature (hσ : |σ| = 1) (b : Free) :
    Curvature (b.wave σ - keptFree b) (b.mass * (1/10^10)) := by
  have he :
      b.wave σ - keptFree b =
      (fun t => b.background * (σ * backgroundDual t)) +
      (fun t => b.periodic * signed σ (periodicDirect .double 0) (periodicDual .double 0) t) +
      (fun t => b.doublePole * (σ * poleDual .double 0 t)) +
      (fun t => b.simplePole * (σ * poleDual .simple 0 t)) := by
    funext t
    simp only [Free.wave,keptFree,Pi.sub_apply,Pi.add_apply,signed]
    ring
  rw [he,Free.mass,add_mul,add_mul,add_mul]
  exact ((((Curvature.background hσ).scale _).add ((Curvature.periodic hσ .double 0).scale _)).add
    ((Curvature.poleDual hσ .double 0).scale _)).add ((Curvature.poleDual hσ .simple 0).scale _)

theorem column_curvature_far (hσ : |σ| = 1) (i : FinIndex) :
    Curvature (column σ i.1 i.2 - keptColumn i) (1/10^10 + beyond i * 160) := by
  by_cases hc : i.1.val ∈ coreNodes
  · have hl := (by decide : ∀ n ∈ coreNodes, n ≤ 57) _ hc
    simpa only [column,direct,dual,ite_true,keptColumn,hc,not_true_eq_false,false_and,
      ite_false,sub_zero,beyond,not_lt.mpr hl,zero_mul,add_zero] using
      Curvature.periodic hσ (order i.2) i.1
  by_cases hl : i.1.val ≤ 57
  · have he : column σ i.1 i.2 - keptColumn i =
        fun t => σ * poleDual (order i.2) i.1 t := by
      funext t
      simp [column,direct,dual,keptColumn,hc,hl,signed]
    rw [he,beyond,ite_eq_right (not_lt.mpr hl),zero_mul,add_zero]
    exact Curvature.poleDual hσ _ _
  · simpa only [column,direct,dual,ite_eq_right hc,keptColumn,hl,and_false,ite_false,sub_zero,
      beyond,lt_of_not_ge hl,ite_true,one_mul,add_comm (1/10^10:ℝ)] using
      Curvature.pole hσ (order i.2) i.1

theorem signed_curvature_far (hσ : |σ| = 1) (I : FiniteInverse σ) (b : Free)
    (hg : Far.ControlledTarget g) (hs : SizeBounds b (finiteSolution I g b)) :
    Curvature (residual I g (b.wave σ) - (Bracket.ofCoefficients b (finiteSolution I g b)).part)
      (1/10^6) := by
  let x := finiteSolution I g b
  have h := (Curvature.target hg).add ((free_curvature hσ b).add
    (Curvature.sum Finset.univ (fun i : FinIndex => column σ i.1 i.2 - keptColumn i) x
      (fun i => 1/10^10 + beyond i * 160) (column_curvature_far hσ)))
  apply (h.mono ?_).congr
  · intro t ht
    change g t + (b.wave σ t - keptFree b t +
      (∑ i : FinIndex, x i * (column σ i.1 i.2 - keptColumn i) t)) =
      g t + (b.wave σ t + wave σ x t) - (Bracket.ofCoefficients b x).part t
    rw [← kept_eq_part b x ht,kept,wave_eq_sum]
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    rw [show (∑ i : FinIndex, x i * column σ i.1 i.2 t) =
        (∑ i : FinIndex, column σ i.1 i.2 t * x i) from
          Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
    ring
  · have he : (∑ i : FinIndex, |x i| * (1/10^10 + beyond i * 160)) =
        ‖x‖ * (1/10^10) + remoteMass x * 160 := by
      rw [coeff_finite_norm,remoteMass,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [he]
    have h₁ : b.mass + ‖x‖ ≤ 500 := hs.mass
    have h₂ : remoteMass x ≤ 1/10^9 := hs.remote
    linarith only [h₁,h₂]

theorem Bracket.Positive.far {w : Bracket} {f : ℝ → ℝ}
    (h : w.Positive) (hc : Curvature (f - w.part) (1/10^6)) : FarBound f :=
  ⟨w.base,w.c,w.d,1/10000,1/10^6,by norm_num,by norm_num,h,hc.bound⟩

theorem Bracket.Positive.far_half {w z : Bracket} {f g : ℝ → ℝ}
    (hσ : |σ| = 1) (h : (Bracket.half σ w z).Positive)
    (hf : Curvature (f - w.part) (1/10^6)) (hg : Curvature (g - z.part) (1/10^6)) :
    FarBound (Repulsive.half σ f g) := by
  apply h.far
  rw [Bracket.part_half]
  have he : Repulsive.half σ f g - Repulsive.half σ w.part z.part = Repulsive.half σ (f - w.part) (g - z.part) := by
    funext t
    simp only [Repulsive.half,Pi.sub_apply]
    ring
  rw [he]
  exact hf.half hg hσ

end Vortex.Repulsive
end
