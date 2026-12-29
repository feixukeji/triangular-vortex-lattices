import ExactEnergy.RepulsiveCoreJets

/-!
# A single coefficient bound for all tail corrections

The bound of 500 includes the prescribed free entries. It is valid for
either sign once checked for the finite solution.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

variable {σ : ℝ} {g : ℝ → ℝ}

def Free.mass (b : Free) := |b.background| + |b.periodic| + |b.doublePole| + |b.simplePole|

theorem Free.jetLoss (b : Free) (hσ : |σ| = 1) : JetLoss (b.wave σ) (b.mass * (2/10^21)) := by
  have h : (0:ℤ)%36 ∈ residues := by decide
  rw [mass,add_mul,add_mul,add_mul]
  exact ((((JetLoss.background hσ).scale _).add
    ((JetLoss.periodic hσ .double h).scale _)).add
    ((JetLoss.pole hσ .double h (by decide)).scale _)).add
    ((JetLoss.pole hσ .simple h (by decide)).scale _)

theorem wave_jetLoss (hσ : |σ| = 1) (x : Coeff FinIndex) :
    JetLoss (wave σ x) (‖x‖ * (2/10^21)) := by
  have he : wave σ x = fun t => ∑ i : FinIndex, x i * column σ i.1 i.2 t := by
    funext t
    rw [wave_eq_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [he,coeff_finite_norm]
  exact JetLoss.sum _ _ _ (JetLoss.column hσ)

def finiteSolution (I : FiniteInverse σ) (g : ℝ → ℝ) (b : Free) :=
  coefficients I (g + b.wave σ)

theorem residual_budget (hσ : |σ| = 1) (I : FiniteInverse σ) (b : Free)
    (hg : Far.ControlledTarget g)
    (hm : b.mass + ‖finiteSolution I g b‖ ≤ 500) : TailBudget (residual I g (b.wave σ)) := by
  have hj := (JetLoss.target hg).add ((b.jetLoss hσ).add (wave_jetLoss hσ (finiteSolution I g b)))
  refine ⟨hj.summable,?_⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1-1/10^12)]
  change 40145 * 1360001 * (∑' m : tailNodes, profileJetNorm
    (g + (b.wave σ + wave σ (finiteSolution I g b))) m) ≤ _
  linarith only [hj.total,hm]

end Vortex.Repulsive
end
