import ExactFourier.CorrelationLimit
import Vortex.Compactness
import Vortex.IntegrateGap
import ExactEnergy.RepulsiveChecks

/-!
# Ground states and local correlation stability

The two scalar profile checks imply the exact lower bound, rigidity
up to magnetic translation, phase and rotation, and attainment on a
prescribed cell. For varying cells, every cluster point in the topology
of locally uniform convergence is a probability mixture of orientations.
-/

open SQ SQ.Torus MeasureTheory Filter Set
open TriangularVortexLattices.ExactEnergy TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Topology

namespace Vortex
noncomputable section

set_option maxHeartbeats 650000
variable {T : Torus}

/-- Comparison with any fixed unit one-flux reference on the triangular cell. -/
theorem triangular_iff_orbit (u : State T) (t : State triTorus) :
    Triangular u ↔ ∃ r a d : ℂ, ‖r‖ = 1 ∧ ‖d‖ = 1 ∧
      (fun z => u.u.fn (r*z)) = d • magTrans a t.u.fn := by
  constructor
  · intro h
    obtain ⟨r,hr,hsub,hq⟩ := (triangular_iff_quasiPeriodic u).mp h
    obtain ⟨q,v,hv,he⟩ := hsub.restrict_unit u.u u.unit hq
    let f : ℂ → ℂ := fun z => u.u.fn (r*z)
    have hd : IsLLL f := by
      change Differentiable ℂ (hf f)
      rw [show hf f = _ from hf_rotate r hr u.u.fn]
      have hu : Differentiable ℂ (hf u.u.fn) := u.u.isLLL
      fun_prop
    have hp : QuasiPeriodic triTorus.ω f := by
      intro j
      obtain ⟨d,hd',hd''⟩ := hq j
      refine ⟨d,hd',fun z => ?_⟩
      change magTrans (triTorus.lat j) f z = _
      rw [show magTrans (triTorus.lat j) f z = _ from magTrans_rotate r hr _ _ _,
        ← triRot_lat r hr]
      exact hd'' _
    have hm : mass triTorus.ω f = 1 := by
      have hh : mass (triRot r hr).ω u.u.fn = 1 := by
        rw [he]
        change ms v = 1
        rw [← norm_sq_eq_mass,hv,one_pow]
      have heq (x y : ℝ) : r * (x * triTorus.ω 0 + y * triTorus.ω 1) =
          x * (r * triTorus.ω 0) + y * (r * triTorus.ω 1) := by ring
      simpa only [mass,cellAvg,triRot,unitTorus_zero,unitTorus_one,f,heq] using hh
    obtain ⟨w,hw⟩ := (state_iff triTorus f).mpr ⟨hd,hp,hm⟩
    obtain ⟨a,d,hd',he'⟩ := one_flux_translate triTorus_N t.u w.u t.unit w.unit
    exact ⟨r,a,d,hr,hd',hw.symm.trans he'⟩
  · rintro ⟨r,a,d,hr,_,he⟩
    have hr' : r ≠ 0 := norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero)
    have hp : QuasiPeriodic triTorus.ω (fun z => u.u.fn (r*z)) := by
      rw [he]
      intro j
      obtain ⟨s,hs,he'⟩ := quasiPeriodic_magTrans (S := triTorus) t.u.quasi_periodic a j
      refine ⟨s,hs,fun z => ?_⟩
      rw [magTrans_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,he']
      ring
    have hq : QuasiPeriodic (triRot r hr).ω u.u.fn := by
      intro j
      obtain ⟨s,hs,he'⟩ := hp j
      refine ⟨s,hs,fun z => ?_⟩
      change magTrans ((triRot r hr).lat j) u.u.fn z = _
      have hz := he' (z/r)
      change magTrans (triTorus.lat j) (fun x => u.u.fn (r*x)) (z/r) =
        s * u.u.fn (r*(z/r)) at hz
      rw [magTrans_rotate r hr, ← triRot_lat r hr, mul_div_cancel₀ _ hr'] at hz
      exact hz
    obtain ⟨p,v,hv⟩ := Sp.of_fn u.u.isLLL hq
    have hn : v ≠ 0 := by
      intro h
      have hv' : u.u.fn = 0 := hv.symm.trans (congrArg Sp.fn h)
      have h' : u.u = 0 := Subtype.ext hv'
      have hu := u.unit
      simp [h'] at hu
    obtain ⟨c,hc⟩ := one_flux_simpleZeros (triRot_N r hr) v hn
    exact ⟨r,hr,c,hv ▸ hc⟩

namespace Repulsive.SingleChecks
variable {I : FiniteInverse (-1)} (h : SingleChecks I) {a b : ℝ}

include h

theorem node_estimate (ha : 0 ≤ a) (hb : b ≤ b₁ a) (u : State T) :
    epsilon₀ * gapCoefficient a b * nodeGap u ≤ energy a b u - theta triTorus (w a b) := by
  rw [mul_comm epsilon₀, mul_assoc]
  exact integrate_gap u ha hb (fun _ hs hs' => (h.U_gaps u hs hs').1)
    (fun _ hs hs' => (h.W_gaps u hs hs').1)

/-- The true-shell bound of Theorem 3, including the endpoint. -/
theorem stability (ha : 0 ≤ a) (hb : b ≤ b₁ a) (u : State T) :
    5/10^7 * gapCoefficient a b * shellGap u ≤ energy a b u - theta triTorus (w a b) := by
  change stableMargin * _ * _ ≤ _
  rw [mul_comm stableMargin, mul_assoc]
  exact integrate_gap u ha hb (fun _ hs hs' => (h.U_gaps u hs hs').2)
    (fun _ hs hs' => (h.W_gaps u hs hs').2)

theorem contact_stability (u : State T) :
    5/10^7 * shellGap u ≤ deficit u (G 1) :=
  contact_of_U u (fun _ hs hs' => (h.U_gaps u hs hs').2)

theorem dipole_stability (ha : 0 ≤ a) (u : State T) :
    5/10^7 * moment a 1 0 * shellGap u ≤ deficit u (fun x => F a (Real.sqrt x) * G 1 x) := by
  rw [mul_right_comm]
  exact dipole_deficit_of_U u ha (fun _ hs hs' => (h.U_gaps u hs hs').2)

/-- Theorem 1(i) with the simple-zero characterization of the equality case. -/
theorem ground_state (ha : 0 ≤ a) (hb : b ≤ b₁ a) (u : State T) :
    theta triTorus (w a b) ≤ energy a b u ∧
      (energy a b u = theta triTorus (w a b) ↔ Triangular u) := by
  have hp : 0 < epsilon₀ * gapCoefficient a b :=
    mul_pos (by norm_num [epsilon₀]) (gap_coefficient_pos ha hb)
  have hs := h.node_estimate ha hb u
  refine ⟨sub_nonneg.mp ((mul_nonneg hp.le (nodeGap_nonneg u)).trans hs),
    fun he => ?_,triangular_energy a b u⟩
  by_contra hn
  exact (mul_pos hp ((nodeGap_pos_iff u).mpr hn)).not_ge (hs.trans_eq (sub_eq_zero.mpr he))

theorem equality_orbit (ha : 0 ≤ a) (hb : b ≤ b₁ a) (u : State T) (t : State triTorus) :
    energy a b u = theta triTorus (w a b) ↔ ∃ r x d : ℂ, ‖r‖ = 1 ∧ ‖d‖ = 1 ∧
      (fun z => u.u.fn (r*z)) = d • magTrans x t.u.fn :=
  (h.ground_state ha hb u).2.trans (triangular_iff_orbit u t)

theorem attained_iff (ha : 0 ≤ a) (hb : b ≤ b₁ a) (p : T.Phase) :
    (∃ (u : Sp p) (hu : ‖u‖ = 1),
      energy a b (⟨p,u,hu⟩ : State T) = theta triTorus (w a b)) ↔ Compatible T := by
  rw [← triangular_iff_compatible T p]
  constructor
  · rintro ⟨u,hu,he⟩
    exact ⟨u,hu,(h.ground_state ha hb (⟨p,u,hu⟩ : State T)).2.mp he⟩
  · rintro ⟨u,hu,ht⟩
    exact ⟨u,hu,triangular_energy a b (⟨p,u,hu⟩ : State T) ht⟩

theorem contact_bound (ha : 0 ≤ a) (hb : b ≤ b₁ a) (u : State T) :
    0 ≤ deficit u (G 1) ∧ deficit u (G 1) ≤ Contact.M / (epsilon₀ * gapCoefficient a b) *
      (energy a b u - theta triTorus (w a b)) := by
  have hp : 0 < epsilon₀ * gapCoefficient a b :=
    mul_pos (by norm_num [epsilon₀]) (gap_coefficient_pos ha hb)
  refine ⟨(mul_nonneg (by norm_num) (shellGap_nonneg _)).trans (h.contact_stability u),?_⟩
  apply ((le_abs_self _).trans (Contact.deficit_bound I u)).trans
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr
    (by rw [mul_comm]; exact h.node_estimate ha hb u)) Contact.M_pos.le

variable {S : ℕ → Torus} (u : ∀ n, State (S n))

theorem node_limit (ha : 0 ≤ a) (hb : b ≤ b₁ a)
    (he : Tendsto (fun n => energy a b (u n) - theta triTorus (w a b)) atTop (𝓝 0)) :
    Tendsto (fun n => nodeGap (u n)) atTop (𝓝 0) := by
  have hp : 0 < epsilon₀ * gapCoefficient a b :=
    mul_pos (by norm_num [epsilon₀]) (gap_coefficient_pos ha hb)
  refine squeeze_zero (fun _ => nodeGap_nonneg _) ?_
    (by simpa only [zero_div] using he.div_const (epsilon₀ * gapCoefficient a b))
  intro n
  rw [le_div_iff₀ hp,mul_comm]
  exact h.node_estimate ha hb (u n)

/-- Any locally uniform limit along any subsequence is an orientation
mixture, including convergence of the original sequence. Pointwise
convergence of that subsequence already suffices for the identification. -/
theorem limit_mixture (ha : 0 ≤ a) (hb : b ≤ b₁ a)
    (he : Tendsto (fun n => energy a b (u n) - theta triTorus (w a b)) atTop (𝓝 0))
    (t : State triTorus) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {f : ℂ → ℝ}
    (hf : ∀ y, Tendsto (fun n => correlation (u (φ n)).u y) atTop (𝓝 (f y))) :
    ∃ η : ProbabilityMeasure Circle, f = orientationMixture t η := by
  let v (n) : State (S (φ n)) := u (φ n)
  obtain ⟨η,ψ,hψ,hη⟩ := mixture_of_node_limit v I t ((h.node_limit u ha hb he).comp hφ)
  refine ⟨η,funext fun y => tendsto_nhds_unique ((hf y).comp hψ.tendsto_atTop) ?_⟩
  exact (tendstoLocallyUniformlyOn_univ.mpr hη).tendsto_at (mem_univ y)

/-- Compact closure and the full cluster-point assertion in Theorem 3. -/
theorem correlation_limits (ha : 0 ≤ a) (hb : b ≤ b₁ a)
    (he : Tendsto (fun n => energy a b (u n) - theta triTorus (w a b)) atTop (𝓝 0))
    (t : State triTorus) :
    IsCompact (closure (range fun n => correlationMap (u n))) ∧
      ∀ f : C(ℂ,ℝ), MapClusterPt f atTop (fun n => correlationMap (u n)) →
        ∃ η : ProbabilityMeasure Circle, (f : ℂ → ℝ) = orientationMixture t η := by
  refine ⟨near_minimizer_precompact ha hb u he, fun f hf => ?_⟩
  obtain ⟨φ,hφ,ht⟩ := hf.tendsto_subseq
  apply h.limit_mixture u ha hb he t hφ.tendsto_atTop
  intro y
  exact (tendstoLocallyUniformlyOn_univ.mpr
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht)).tendsto_at (mem_univ y)

end Repulsive.SingleChecks
end
end Vortex
