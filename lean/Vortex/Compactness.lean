import Vortex.Correlation
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Precompactness of correlations with varying magnetic periods

We obtain compact closure on every energy sublevel below the guaranteed
threshold. The topology on C(ℂ,ℝ) is uniform convergence on compact sets.
-/
noncomputable section
open SQ Set Filter TriangularVortexLattices.ExactEnergy
open scoped Real Topology
namespace Vortex

/-- All correlations with contact energy at most M, with no fixed cell. -/
def correlationFamily (M : ℝ) : Set C(ℂ,ℝ) :=
  {f | ∃ (T : Torus) (u : State T), spectrum u (G 1) ≤ M ∧ correlationMap u = f}

theorem correlations_compact_closure (M : ℝ) (hM : 0 ≤ M) :
    IsCompact (closure (correlationFamily M)) := by
  have hu : UniformEquicontinuous (fun f : correlationFamily M => (f.val : ℂ → ℝ)) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    let L := Real.sqrt (2*π) * M
    have hL : 0 ≤ L := by unfold L; positivity
    refine ⟨ε / (L+1), by positivity, ?_⟩
    intro y z hyz f
    obtain ⟨T,u,h,he⟩ := f.property
    change dist (f.val y) (f.val z) < ε
    rw [← he]
    have hd := (lt_div_iff₀ (by positivity : 0 < L+1)).mp hyz
    have hm : Real.sqrt (2*π) * spectrum u (G 1) ≤ L :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    exact (correlation_lipschitz u y z).trans_lt
      ((mul_le_mul_of_nonneg_right hm dist_nonneg).trans_lt (by nlinarith [dist_nonneg (x := y) (y := z)]))
  haveI : T2Space (UniformOnFun ℂ ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun y =>
      mem_sUnion_of_mem (mem_singleton y) isCompact_singleton)
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun f : C(ℂ,ℝ) => (f : ℂ → ℝ)) (𝔖 := {K | IsCompact K})
    (fun _ h => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun K _ => hu.equicontinuous.equicontinuousOn K) ?_
  intro K _ y _
  refine ⟨Icc (-M) M,isCompact_Icc,?_⟩
  rintro _ ⟨T,u,h,rfl⟩
  exact abs_le.mp ((correlation_abs_le u y).trans h)

theorem energy_sublevel_compact {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ b₁ a) (D : ℝ) :
    IsCompact (closure {f : C(ℂ,ℝ) | ∃ (T : Torus) (u : State T),
      energy a b u ≤ D ∧ correlationMap u = f}) := by
  have hp := contactFactor_pos ha
  refine (correlations_compact_closure (max 0 (D / contactFactor a))
    (le_max_left _ _)).of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro _ ⟨T,u,h,rfl⟩
  refine ⟨T,u,le_max_of_le_right ?_,rfl⟩
  rw [le_div_iff₀ hp,mul_comm]
  exact (energy_coercive u ha hb).trans h

/-- The precompactness assertion of Theorem 3 for arbitrary changing tori. -/
theorem near_minimizer_precompact {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ b₁ a)
    {T : ℕ → Torus} (u : ∀ n, State (T n))
    (h : Tendsto (fun n => energy a b (u n) - theta triTorus (w a b)) atTop (𝓝 0)) :
    IsCompact (closure (range fun n => correlationMap (u n))) := by
  obtain ⟨D,hD⟩ := h.bddAbove_range
  refine (energy_sublevel_compact ha hb (D + theta triTorus (w a b))).of_isClosed_subset
    isClosed_closure (closure_mono ?_)
  rintro _ ⟨n,rfl⟩
  exact ⟨T n,u n,sub_le_iff_le_add.mp (hD ⟨n,rfl⟩),rfl⟩

theorem near_minimizer_subsequence {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ b₁ a)
    {T : ℕ → Torus} (u : ∀ n, State (T n))
    (h : Tendsto (fun n => energy a b (u n) - theta triTorus (w a b)) atTop (𝓝 0)) :
    ∃ (f : C(ℂ,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformly (fun n y => correlation (u (φ n)).u y) f atTop := by
  obtain ⟨f,_,φ,hm,hf⟩ := (near_minimizer_precompact ha hb u h).tendsto_subseq
    (x := fun n => correlationMap (u n)) (fun n => subset_closure (mem_range_self n))
  exact ⟨f,φ,hm,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hf⟩

end Vortex
