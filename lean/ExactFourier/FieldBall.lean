import ExactFourier.WeightedMass
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Compact sets of polynomially bounded Landau-level fields

The compact-open topology on the physical fields is unchanged after
multiplication by the Gaussian lift. Cauchy's estimate bounds the derivatives
of the lifts on each disk. Apply Arzelà–Ascoli in these coordinates.
-/

open SQ SQ.Torus MeasureTheory Set Filter
open scoped Real Topology

namespace Vortex
noncomputable section

set_option maxHeartbeats 650000

def fieldBall (M : ℝ) : Set C(ℂ,ℂ) :=
  {f | IsLLL f ∧ ∀ z, ‖f z‖ ^ 2 ≤ M * (1+‖z‖)^4}

lemma fieldBall_mono : Monotone fieldBall := by
  intro M N hMN f hf
  exact ⟨hf.1,fun z => (hf.2 z).trans (mul_le_mul_of_nonneg_right hMN (by positivity))⟩

private def liftField (f : C(ℂ,ℂ)) : C(ℂ,ℂ) := ⟨hf f, by unfold hf; fun_prop⟩

private lemma continuous_liftField : Continuous liftField := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : C(ℂ,ℂ) × ℂ => hf q.1 q.2)
  unfold hf
  fun_prop

private lemma embedding_liftField : Topology.IsClosedEmbedding liftField := by
  let inv (g : C(ℂ,ℂ)) : C(ℂ,ℂ) :=
    ⟨fun z => g z * (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ),by fun_prop⟩
  have hi : Function.LeftInverse inv liftField :=
    fun f => ContinuousMap.ext fun z => (eq_hf f z).symm
  refine hi.isClosedEmbedding ?_ continuous_liftField
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : C(ℂ,ℂ) × ℂ => q.1 q.2 * (Real.exp (-(π * ‖q.2‖ ^ 2 / 2)) : ℂ))
  fun_prop

theorem fieldBall_closed (M : ℝ) : IsClosed (fieldBall M) := by
  rw [isClosed_iff_forall_filter]
  intro f F hF hmem hlim
  have ht : Tendsto id F (𝓝 f) := tendsto_id'.mpr hlim
  have he : ∀ᶠ g in F, g ∈ fieldBall M := le_principal_iff.mp hmem
  constructor
  · have hu := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      ((continuous_liftField.tendsto f).comp ht)
    refine differentiableOn_univ.mp (hu.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_univ)
    filter_upwards [he] with g hg using differentiableOn_univ.mpr hg.1
  · intro z
    have hc : Continuous (fun g : C(ℂ,ℂ) => ‖g z‖ ^ 2) := by fun_prop
    refine le_of_tendsto ((hc.tendsto f).comp ht) ?_
    filter_upwards [he] with g hg using hg.2 z

private def liftBound (M : ℝ) (z : ℂ) := √(M * (1+‖z‖)^4) * Real.exp (π * ‖z‖^2 / 2)

private lemma fieldBall_liftBound {M : ℝ} {f : C(ℂ,ℂ)} (h : f ∈ fieldBall M) (z : ℂ) :
    ‖hf f z‖ ≤ liftBound M z := by
  rw [hf,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),liftBound]
  exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (h.2 z)) (Real.exp_pos _).le

private lemma fieldBall_equicontinuous (M : ℝ) :
    Equicontinuous (fun f : fieldBall M => hf f.val) := by
  intro z
  obtain ⟨B,hB⟩ := (isCompact_closedBall z 2).exists_bound_of_continuousOn
    (f := liftBound M) (by unfold liftBound; fun_prop)
  have hB0 := (norm_nonneg _).trans (hB z (Metric.mem_closedBall_self (by norm_num)))
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε/(B+1)),by positivity,?_⟩
  intro y hy f
  have hd : Differentiable ℂ (hf f.val) := f.property.1
  have hdy (x : ℂ) (hx : x ∈ Metric.closedBall z 1) : ‖deriv (hf f.val) x‖ ≤ B := by
    rw [← div_one B]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hd.diffContOnCl ?_
    intro w hw
    refine (fieldBall_liftBound f.property w).trans ((le_abs_self _).trans (hB w ?_))
    rw [Metric.mem_sphere] at hw
    rw [Metric.mem_closedBall] at hx ⊢
    linarith [dist_triangle w x z]
  obtain ⟨hy1,hy2⟩ := lt_min_iff.mp hy
  have hb := (convex_closedBall z (1 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hd x) hdy (Metric.mem_closedBall_self zero_le_one)
    (Metric.mem_closedBall.mpr hy1.le)
  rw [dist_comm,dist_eq_norm]
  refine hb.trans_lt ?_
  rw [← dist_eq_norm]
  have h := (lt_div_iff₀ (by positivity : 0 < B+1)).mp hy2
  nlinarith [dist_nonneg (x := y) (y := z)]

/-- Compactness in the topology of locally uniform convergence, with no period assumption. -/
theorem fieldBall_compact (M : ℝ) : IsCompact (fieldBall M) := by
  haveI : T2Space (UniformOnFun ℂ ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun z =>
      mem_sUnion_of_mem (mem_singleton z) isCompact_singleton)
  rw [← (fieldBall_closed M).closure_eq]
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun f : C(ℂ,ℂ) => hf f) (𝔖 := {K | IsCompact K})
    (fun _ h => h) (ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding.comp
      embedding_liftField) (fun K _ => (fieldBall_equicontinuous M).equicontinuousOn K) ?_
  intro K _ z _
  refine ⟨Metric.closedBall 0 (liftBound M z),isCompact_closedBall _ _,?_⟩
  intro f hf'
  rw [Metric.mem_closedBall,dist_zero_right]
  exact fieldBall_liftBound hf' z

variable {T : Torus}

def originMap (u : State T) (p : ℝ × ℝ) : C(ℂ,ℂ) :=
  ⟨originField u p, (originField_LLL u p).cont⟩

theorem continuous_originMap (u : State T) : Continuous (originMap u) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_originField u)

theorem originMap_mem_fieldBall (u : State T) (p : ℝ × ℝ) :
    originMap u p ∈ fieldBall (weightedMass (originField u p) / submeanConstant) := by
  obtain ⟨_,h⟩ := originField_bounded u
  exact ⟨originField_LLL u p,weightedMass_control (originField_LLL u p) (h p)⟩

end
end Vortex
