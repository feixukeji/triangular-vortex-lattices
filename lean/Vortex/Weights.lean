import ExactCertificates.Stability
import ExactIntegration.Moments
import Vortex.Spectrum

/-!
# Weights in the basic and true-shell estimates
-/
noncomputable section
open SQ SQ.Torus TriangularVortexLattices.ExactCertificates
open scoped Real
namespace Vortex
variable {T : Torus}

def nodeWeight (x : ℝ) : ℝ :=
  if x = 0 then 0 else G ((17/50)*beta) x * integerDist nodes (beta*x)^2

def shellWeight (x : ℝ) : ℝ :=
  if x = 0 then 0 else stabilityWeight (beta*x)

def nodeGap (u : State T) := spectrum u nodeWeight
def shellGap (u : State T) := spectrum u shellWeight

@[simp] lemma nodeWeight_zero : nodeWeight 0 = 0 := by simp [nodeWeight]
@[simp] lemma shellWeight_zero : shellWeight 0 = 0 := by simp [shellWeight]

lemma nodeWeight_nonneg (x : ℝ) : 0 ≤ nodeWeight x := by
  unfold nodeWeight
  split
  · exact le_rfl
  · exact mul_nonneg (G_pos _ _).le (sq_nonneg _)

lemma shellWeight_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ shellWeight x := by
  have hβ := beta_pos
  unfold shellWeight
  split
  · exact le_rfl
  · rw [stabilityWeight_eq]
    positivity

lemma nodeWeight_le {x : ℝ} (hx : 0 ≤ x) :
    nodeWeight x ≤ G ((17/50)*beta) x * 9 := by
  unfold nodeWeight
  split
  · exact mul_nonneg (G_pos _ _).le (by norm_num)
  · apply mul_le_mul_of_nonneg_left _ (G_pos _ _).le
    exact (pow_le_pow_left₀ (integerDist_nonneg _ _)
      (node_distance_le_three (mul_nonneg beta_pos.le hx)) 2).trans_eq (by norm_num)

lemma shellWeight_le {x : ℝ} (hx : 0 ≤ x) :
    shellWeight x ≤ G ((17/50)*beta) x * 12 := by
  have ht := mul_nonneg beta_pos.le hx
  unfold shellWeight
  split
  · exact mul_nonneg (G_pos _ _).le (by norm_num)
  rw [stabilityWeight_eq, show Real.exp (-π * (17/50) * (beta*x)) = G ((17/50)*beta) x by
    unfold G; congr 1; ring]
  apply mul_le_mul_of_nonneg_left _ (G_pos _ _).le
  refine (mul_le_mul_of_nonneg_left (shell_distance_sq_le ht) (by positivity :
    0 ≤ Real.exp (-(beta*x)) / (1+beta*x) * (4/3))).trans ?_
  rw [show Real.exp (-(beta*x)) / (1+beta*x) * (4/3) * (9 * (1+beta*x)) =
    12 * Real.exp (-(beta*x)) by field_simp; ring]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]

theorem summable_nodeWeight (T : Torus) :
    Summable (fun k => nodeWeight (sk T k)) := by
  have h := beta_pos
  exact Summable.of_nonneg_of_le (fun _ => nodeWeight_nonneg _)
    (fun k => nodeWeight_le (sk_nonneg T k)) ((summable_G T (by positivity)).mul_right 9)

theorem summable_shellWeight (T : Torus) :
    Summable (fun k => shellWeight (sk T k)) := by
  have h := beta_pos
  exact Summable.of_nonneg_of_le (fun k => shellWeight_nonneg (sk_nonneg T k))
    (fun k => shellWeight_le (sk_nonneg T k)) ((summable_G T (by positivity)).mul_right 12)

theorem nodeGap_nonneg (u : State T) : 0 ≤ nodeGap u :=
  tsum_nonneg fun k => mul_nonneg (nodeWeight_nonneg _) (q_bounds u k).1

theorem shellGap_nonneg (u : State T) : 0 ≤ shellGap u :=
  tsum_nonneg fun k => mul_nonneg (shellWeight_nonneg (sk_nonneg T k)) (q_bounds u k).1

end Vortex
