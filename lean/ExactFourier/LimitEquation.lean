import ExactFourier.ShellContinuity

/-!
# The plane equation for limiting field laws

A test is continuous after restriction to any fixed polynomial growth set.
Markov's inequality and the uniform growth tails therefore pass each test to
the weak limit. The support of the restricted measure then satisfies every
test simultaneously, since each zero set is relatively closed.
-/

open SQ SQ.Torus MeasureTheory Set Filter
open scoped Real Topology ENNReal FourierTransform ContDiff

namespace Vortex
noncomputable section

set_option maxHeartbeats 200000

variable {S : ℕ → Torus} (u : ∀ n, State (S n))
  {μ : ProbabilityMeasure C(ℂ,ℂ)}

theorem originLaw_limit_le_test
    (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    {F : C(ℂ,ℂ) → ℝ} (hc : ∀ M, ContinuousOn F (fieldBall M))
    (hn : ∀ f, 0 ≤ F f) (hi : ∀ n, Integrable (fun p => F (originMap (u n) p)) mu01)
    (ht : Tendsto (fun n => ∫ p, F (originMap (u n) p) ∂mu01) atTop (𝓝 0))
    {a : ℝ} (ha : 0 < a) : ∀ᵐ (f : C(ℂ,ℂ)) ∂(μ : Measure C(ℂ,ℂ)), F f ≤ a := by
  rw [ae_iff]
  by_contra h
  obtain ⟨ε,_,hε,hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr h)
  have hε' := half_pos (ENNReal.ofReal_pos.mp hε)
  obtain ⟨m,hm⟩ := originLaw_uniform_tail hε'
  let K := fieldBall m ∩ F ⁻¹' Iic a
  have hK : IsClosed K := (hc m).preimage_isClosed_of_isClosed (fieldBall_closed _) isClosed_Iic
  apply not_le.mpr hlt
  refine (measure_mono (t := Kᶜ) ?_).trans ?_
  · exact fun _ hf hg => hf hg.2
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hK.isOpen_compl).trans
    (liminf_le_of_frequently_le (Eventually.frequently ?_))
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos ha hε'))] with n hn'
  let T := {p | a ≤ F (originMap (u n) p)}
  have hT : mu01 T ≤ ENNReal.ofReal (ε/2) := by
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_iff_right₀ ha).mp ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun p => hn _) (hi n) a).trans hn'.le)
  have hb := hm (u n)
  rw [originLaw_apply _ (fieldBall_closed _).isOpen_compl.measurableSet] at hb
  rw [originLaw_apply _ hK.isOpen_compl.measurableSet]
  refine (measure_mono (t := originMap (u n) ⁻¹' (fieldBall m)ᶜ ∪ T) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hb hT).trans_eq ?_))
  · intro p hp
    by_cases hb' : originMap (u n) p ∈ fieldBall m
    · right
      change a ≤ F (originMap (u n) p)
      exact le_of_not_gt fun hlt => hp ⟨hb',hlt.le⟩
    · exact Or.inl hb'
  · rw [← ENNReal.ofReal_add hε'.le hε'.le,add_halves]

/-- The distributional shell equation against every compactly supported
smooth test, in the Fourier transform convention of the paper. -/
def PlaneShellEquation (f : ℂ → ℂ) : Prop :=
  ∀ ψ : ℂ → ℂ, HasCompactSupport ψ → ContDiff ℝ ∞ ψ →
    densityFilter (𝓕⁻ (shellMultiplier * ψ)) f = 0

theorem originLaw_limit_one_shellTest
    (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    (hg : Tendsto (fun n => nodeGap (u n)) atTop (𝓝 0))
    {ψ : ℂ → ℂ} (hc : HasCompactSupport ψ) (hd : ContDiff ℝ ∞ ψ) :
    ∀ᵐ (f : C(ℂ,ℂ)) ∂(μ : Measure C(ℂ,ℂ)), densityFilter (𝓕⁻ (shellMultiplier * ψ)) f = 0 := by
  let F (f : C(ℂ,ℂ)) := ‖densityFilter (𝓕⁻ (shellMultiplier * ψ)) f‖ ^ 2
  have h : ∀ᵐ (f : C(ℂ,ℂ)) ∂(μ : Measure C(ℂ,ℂ)), ∀ k : ℕ, F f ≤ 1 / (k+1 : ℝ) := by
    apply ae_all_iff.mpr
    intro k
    refine originLaw_limit_le_test u hμ (F := F) (a := 1 / (k+1 : ℝ)) ?_ (fun _ => sq_nonneg _)
      (fun n => shellTest_origin_integrable (u n) hc hd) (shellFilter_tendsto u hg hc hd)
      (by positivity)
    intro M
    exact (shellTest_continuousOn hc hd M).norm.pow 2
  filter_upwards [h] with f hf
  by_contra hne
  have hp : 0 < F f := pow_pos (norm_pos_iff.mpr hne) _
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp
  exact hk.not_ge (hf k)

theorem originLaw_limit_shell
    (hμ : Tendsto (fun n => originLaw (u n)) atTop (𝓝 μ))
    (hg : Tendsto (fun n => nodeGap (u n)) atTop (𝓝 0)) :
    ∀ᵐ (f : C(ℂ,ℂ)) ∂(μ : Measure C(ℂ,ℂ)), PlaneShellEquation f := by
  let ν (m : ℕ) := (μ : Measure C(ℂ,ℂ)).restrict (fieldBall m)
  have hs : ∀ᵐ (f : C(ℂ,ℂ)) ∂(μ : Measure C(ℂ,ℂ)), ∀ m : ℕ, f ∈ fieldBall m → f ∈ (ν m).support := by
    refine ae_all_iff.mpr fun m => (ae_restrict_iff' (fieldBall_closed m).measurableSet).mp ?_
    exact Measure.support_mem_ae
  filter_upwards [originLaw_limit_fieldBall u hμ, hs] with f hf hs'
  obtain ⟨m,hm⟩ := hf
  intro ψ hc hd
  let K := fieldBall m ∩ (fun g : C(ℂ,ℂ) => densityFilter (𝓕⁻ (shellMultiplier * ψ)) g) ⁻¹' {0}
  have hK : IsClosed K := (shellTest_continuousOn hc hd m).preimage_isClosed_of_isClosed
    (fieldBall_closed m) isClosed_singleton
  have hfull : K ∈ ae (ν m) := by
    change ∀ᵐ g ∂(μ : Measure C(ℂ,ℂ)).restrict (fieldBall m), g ∈ K
    rw [ae_restrict_iff' (fieldBall_closed m).measurableSet]
    filter_upwards [originLaw_limit_one_shellTest u hμ hg hc hd] with g he hmem
    exact ⟨hmem,he⟩
  exact (Measure.support_subset_of_isClosed hK hfull (hs' m hm)).2

end
end Vortex
