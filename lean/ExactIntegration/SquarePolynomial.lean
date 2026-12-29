module

public import ExactIntegration.Comparison

/-!
# A polynomial certificate for the 1.65 percent comparison

Instead of subdividing the angular interval, we bound the rational shell
correction from above by a quadratic plus the contact polynomial. After
subtracting the derivative of a nonnegative primitive, the error is the
sum of two squares and a polynomial with strictly positive coefficients.
The moment recurrence integrates the derivative terms at every thickness.
-/

@[expose] public section

noncomputable section
open Real MeasureTheory Set
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates
namespace Vortex.SquareBounds

def lowerSq (u : ℝ) := 0.0031 / D u 0.867 + 0.004 / D u 1.734
def upperSq (u : ℝ) :=
  0.0031027 / D u 0.866 + 0.0040031 / D u 1.732 +
  0.0000847 / D u 3.464 + 0.0000134 / D u 4.33
def lowerTri (u : ℝ) := 0.0004506 / D u 3 + 0.0000269 / D u 4

def allowance (u : ℝ) := 0.09575 - 0.0509*u - 0.0061*u^2

theorem allowance_pos {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : 0 < allowance u := by
  unfold allowance
  nlinarith

private theorem D_s {z : ℝ} (hz : 0 < z) (t : ℝ) :
    D (s z) t = (z+t)/(1+z) := by
  unfold D s
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem lower_polynomial {z : ℝ} (hz : 0 < z) :
    0.02075 * p (s z) < lowerSq (s z) - 0.00049 := by
  simp only [lowerSq,D_s hz,p]
  unfold s
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity

set_option maxHeartbeats 3000000 in
theorem upper_polynomial {z : ℝ} (hz : 0 < z) :
    upperSq (s z) + 0.0000035 - lowerTri (s z) <
      0.02074 * (p (s z) + allowance (s z)) := by
  simp only [upperSq,lowerTri,D_s hz,p,allowance]
  unfold s
  field_simp
  apply sub_pos.mp
  ring_nf
  positivity

/-- The derivative term obtained from the j-th primitive for the moment
recurrence before the exponential weight is differentiated. -/
def derivPoly (j : ℕ) (u : ℝ) :=
  (j + (1/2 : ℝ)) * u^j - (j+1:ℝ) * u^(j+1)

def derivDiff (j : ℕ) (u : ℝ) :=
  derivPoly j u - 2 * derivPoly (j+1) u + derivPoly (j+2) u

def minor (u : ℝ) :=
  0.03289 * derivDiff 0 u + 0.01282 * derivDiff 1 u +
  0.00545 * derivDiff 2 u + 0.01507 * derivDiff 3 u

set_option maxHeartbeats 800000 in
theorem minor_lt {u : ℝ} (hu : 0 < u) (hv : 0.1378 ≤ v) :
    minor u < 0.0165 * C v u - u * (1-u) * allowance u := by
  have h : C 0.1378 u ≤ C v u := by
    unfold C
    linarith [mul_le_mul_of_nonneg_right hv hu.le]
  suffices minor u < 0.0165 * C 0.1378 u - u * (1-u) * allowance u by linarith
  let A := 0.0014911 + 0.082036*u - 0.3427699*u^2 + 0.3006959*u^3
  let B := -0.0071258 + 0.0634453*u - 0.0795864*u^2
  have hq : 0 < 0.0165 * C 0.1378 u - u * (1-u) * allowance u - minor u - A^2 - B^2 := by
    unfold A B C p allowance minor derivDiff derivPoly
    push_cast
    ring_nf
    positivity
  linarith [sq_nonneg A, sq_nonneg B]


/-- Both existence and value of an integral against the thickness measure. -/
def Eval (a : ℝ) (f : ℝ → ℝ) (y : ℝ) : Prop :=
  IntegrableOn (fun z => f (s z) * lambdaDensity a 1 z) (Ioi 0) ∧
  (∫ z in Ioi (0 : ℝ), f (s z) * lambdaDensity a 1 z) = y

namespace Eval

variable {a x y c : ℝ} {f g : ℝ → ℝ}

theorem add (hf : Eval a f x) (hg : Eval a g y) : Eval a (fun u => f u + g u) (x+y) := by
  unfold Eval
  simp only [add_mul]
  exact ⟨hf.1.fun_add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem sub (hf : Eval a f x) (hg : Eval a g y) : Eval a (fun u => f u - g u) (x-y) := by
  unfold Eval
  simp only [sub_mul]
  exact ⟨hf.1.sub' hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

theorem mul (hf : Eval a f x) (c : ℝ) : Eval a (fun u => c * f u) (c*x) := by
  unfold Eval
  simp only [mul_assoc]
  exact ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

theorem lt (hf : Eval a f x) (hg : Eval a g y)
    (h : ∀ z, 0 < z → f (s z) < g (s z)) : x < y := by
  let w := fun z => (g (s z) - f (s z)) * lambdaDensity a 1 z
  have hp (z : ℝ) (hz : 0 < z) : 0 < w z :=
    mul_pos (sub_pos.mpr (h z hz)) (lambdaDensity_pos a one_pos hz)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (hp z hz).le
  rw [← sub_pos, ← (hg.sub hf).2]
  change 0 < ∫ z in Ioi (0:ℝ), w z
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg (hg.sub hf).1,
    Set.inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support w from
      fun z hz => (hp z hz).ne'), Real.volume_Ioi]
  exact ENNReal.zero_lt_top

end Eval

private theorem eval_power {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    Eval a (fun u => u^j) (moment a 1 j) := ⟨integrableOn_moment ha one_pos j,rfl⟩

private theorem eval_derivPoly {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    Eval a (derivPoly j) ((a * R 1) * R 1 / √π -
      (a * R 1)^2 * ∑ i ∈ Finset.range (j+1), moment a 1 i) := by
  have h := ((eval_power ha j).mul (j + (1/2:ℝ))).sub
    ((eval_power ha (j+1)).mul (j + 1:ℝ))
  refine ⟨h.1, h.2.trans ?_⟩
  linarith [moment_recurrence ha one_pos j]

/-- Taking two consecutive differences cancels the boundary term in
the recurrence and leaves one nonnegative moment difference. -/
theorem eval_derivDiff {a : ℝ} (ha : 0 ≤ a) (j : ℕ) :
    Eval a (derivDiff j) ((a * R 1)^2 * (moment a 1 (j+1) - moment a 1 (j+2))) := by
  have h := ((eval_derivPoly ha j).sub ((eval_derivPoly ha (j+1)).mul 2)).add
    (eval_derivPoly ha (j+2))
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [Finset.sum_range_succ]
  ring

theorem eval_minor {a : ℝ} (ha : 0 ≤ a) : ∃ m, 0 ≤ m ∧ Eval a minor m := by
  have h := ((((eval_derivDiff ha 0).mul 0.03289).add
    ((eval_derivDiff ha 1).mul 0.01282)).add
    ((eval_derivDiff ha 2).mul 0.00545)).add ((eval_derivDiff ha 3).mul 0.01507)
  have hp (j : ℕ) : 0 ≤ (a * R 1)^2 * (moment a 1 (j+1) - moment a 1 (j+2)) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (moment_succ_lt ha one_pos (j+1)).le)
  exact ⟨_, add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hp 0))
    (mul_nonneg (by norm_num) (hp 1))) (mul_nonneg (by norm_num) (hp 2)))
    (mul_nonneg (by norm_num) (hp 3)), h⟩

end Vortex.SquareBounds

end

