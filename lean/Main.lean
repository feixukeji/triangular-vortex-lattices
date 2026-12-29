import Statement
import ExactIntegration.StatementModel
import TriangularVortexLattices
import ExactCertificates.CompactTest
import ExactCertificates.TaylorFactors
import ExactEnergy.RepulsiveCombine
import ExactEnergy.RepulsiveSlices
import ExactIntegration.Asymptotics
import ExactIntegration.Channels
import ExactIntegration.PhysicalEnergy
import ExactIntegration.PoissonRate
import ExactIntegration.Rectangle
import ExactIntegration.SharpContact
import ExactIntegration.Tables
import ExactEnergy.Critical
import ExactEnergy.MatrixFinal
import ExactFourier.NodeLimits
import ExactFourier.SchwartzPairing
import ExactIntegration.PaperBounds
import ExactIntegration.StrictGaussian
import ExactIntegration.TrialExponential
import ExactIntegration.FourierMixture
import ExactIntegration.ContactTransfer
import ExactIntegration.RayDistance
import ExactEnergy.Verified
import ExactEnergy.FourierInequalities

/-!
# Triangular vortex lattices

Proofs of the statements in `Statement.lean`. The Fourier inequalities
use the checked witnesses from `ExactEnergy.Verified`.
-/

noncomputable section
open SQ SQ.Torus Filter MeasureTheory Set
open TriangularVortexLattices TriangularVortexLattices.ExactEnergy
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Topology

namespace Vortex.Paper
open Repulsive
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem admissibility (S : Torus) (f : ℂ → ℂ) :
    (∃ u : State S, u.u.fn = f) ↔ Statement.Admissible S f := state_iff S f

/-- Lemma A, with an actual Schwartz function in each Fourier pair. -/
theorem lemmaA (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    ScalarInequality (U s) 0 ∧ ∃ ℓ, 0 ≤ ℓ ∧ ScalarInequality (ExactCertificates.W s) ℓ := by
  obtain ⟨_,_,h,_⟩ := verified
  exact h.inequalities s hs ht

/-- Lemma B also holds for real scales at least nine. -/
theorem lemmaB {d : ℝ} (hd : d = 3 ∨ d = 4 ∨ d = 7 ∨ 9 ≤ d)
    (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    DualInequality d (TPlus s) ∧ DualInequality d (TMinus s) := by
  obtain ⟨_,_,_,h⟩ := verified
  exact h.inequalities hd s hs ht

theorem ground {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ b₁ a) : Statement.Ground a b := by
  obtain ⟨_,_,h,_⟩ := verified
  refine ⟨fun S u => ?_,fun S p => h.attained_iff ha hb p⟩
  obtain ⟨hl,he⟩ := h.ground_state ha hb u
  exact ⟨hl,he,h.equality_orbit ha hb u⟩

theorem minimum {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ b₁ a) :
    IsLeast (allEnergies a b) (theta triTorus (w a b)) := by
  obtain ⟨t⟩ := state_nonempty triTorus
  refine ⟨⟨triTorus,t,triangular_energy a b t (triangular_on_triTorus t)⟩,?_⟩
  rintro _ ⟨S,u,rfl⟩
  exact ((ground ha hb).1 S u).1

private theorem bc_eq {a : ℝ} (ha : 0 ≤ a) : Statement.Bc a = collapseThreshold a :=
  (collapseThreshold_eq_plane ha).symm

theorem main : Statement.Main := by
  intro a ha
  rw [bc_eq ha,bc_eq le_rfl]
  obtain ⟨hp,hz,hb,hi,hn,_⟩ := collapse ha
  obtain ⟨hs,ht⟩ := square_relative_error ha
  refine ⟨b₁_pos ha,b₂_pos ha,hp,b₁_eq_moments ha,fun _ => ground ha,?_,hs,ht,hb,hi,hn,hz⟩
  intro u b
  obtain ⟨t⟩ := state_nonempty triTorus
  have hc := square_crossing u t ha b
  rw [triangular_energy _ _ t (triangular_on_triTorus t)] at hc
  exact hc

theorem physical : Statement.Physical := by
  obtain ⟨hroot,_,h₁,h₂⟩ := thickness_crossings
  refine ⟨criticalThickness,criticalThickness₂,hroot,h₁,h₂,?_⟩
  intro a aS d ha hp
  dsimp only
  refine ⟨fun hd => ground ha (physicalB_lt_b₁_of_nonpos ha hd hp).le,?_,
    fun hs ht => ground ha (physicalB_le_b₁_of_nonneg ha hs hp ht),?_⟩
  · intro hd
    obtain ⟨t⟩ := state_nonempty triTorus
    refine ⟨fun h => ground ha ((physicalB_le_iff hd hp (b₁_pos ha)).mpr h),?_,?_,?_⟩
    · intro u
      have hh := physical_square_crossing u t ha hd hp
      rw [triangular_energy _ _ t (triangular_on_triTorus t)] at hh
      exact hh
    · rw [bc_eq ha]
      exact physical_boundedBelow_iff ha hd hp
    · rintro rfl h u
      have hh := (physical_square_zero_scattering_iff u t ha hd).mpr h
      rw [triangular_energy _ _ t (triangular_on_triTorus t)] at hh
      exact hh
  · rintro ℓz ℓB hz hB rfl hs hr
    exact ground ha (physicalB_le_b₁_of_length_ratio hz hB hs hp hr)

theorem projected_ground (P : PhysicalParameters) (hp : P.Guaranteed)
    {S : Torus} (u : State S) (t : State triTorus) :
    P.projectedEnergy t ≤ P.projectedEnergy u ∧
      (P.projectedEnergy u = P.projectedEnergy t ↔ Triangular u) ∧
      (P.projectedEnergy u = P.projectedEnergy t ↔ Statement.orbit u t) := by
  obtain ⟨_,_,h,_⟩ := verified
  exact P.triangular_phase h hp u t

theorem node_limit {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ b₁ a)
    {S : ℕ → Torus} (u : ∀ n, State (S n))
    (he : Tendsto (fun n => energy a b (u n) - theta triTorus (w a b)) atTop (𝓝 0)) :
    Tendsto (fun n => nodeGap (u n)) atTop (𝓝 0) := by
  obtain ⟨_,_,h,_⟩ := verified
  exact h.node_limit u ha hb he

theorem stability : Statement.Stability := by
  intro a b ha hb
  obtain ⟨_,_,h,_⟩ := verified
  refine ⟨gap_coefficient_pos ha hb,fun S u => ?_,?_⟩
  · exact ⟨h.stability ha hb u,h.contact_stability u,h.dipole_stability ha u⟩
  intro S u he
  have hn := node_limit ha hb u he
  obtain ⟨t⟩ := state_nonempty triTorus
  refine ⟨fun n => correlationMap (u n),fun n => funext (correlation_cell (u n)),
    (node_gap_correlation_limits u t hn).1,?_⟩
  intro v f hf
  obtain ⟨η,hη⟩ := (node_gap_correlation_limits u v hn).2 f hf
  refine ⟨η,fun y => ?_⟩
  refine (congrFun hη y).trans ?_
  unfold orientationMixture
  exact integral_congr_ae (Eventually.of_forall fun r => correlation_cell v _)

theorem rep : Statement.Rep := by
  intro K hK hn a ha
  obtain ⟨_,_,h,k⟩ := verified
  refine ⟨?_,?_,
    fun _ hα => repulsive_sharp hK hn ha hα⟩
  · intro b α hl hu hα hα'
    obtain ⟨hm,he,hi,hc⟩ := k.minimum h hK hn ha hl hu hα hα'
    exact ⟨hm,fun S X => (he S X).trans (spectral_iff α X),
      fun S X hX => hi S X ((interlaced_iff X).mpr hX),
      fun hK' h₀ h₁ S X => (hc hK' h₀ h₁ S X).trans (interlaced_iff X)⟩
  intro b hb
  exact repulsive_zero_minimum_of_gaps K ha hb (by norm_num [stableMargin] : 0 < stableMargin)
    (fun u _ hs hs' => (h.U_gaps u hs hs').2) (fun u _ hs hs' => (h.W_gaps u hs hs').2)

/-- Equation (multierror), combined with the individual stability bounds. -/
theorem multierror {K : ℕ} (hK : 1 < K) (hn : EisensteinNorm K)
    {a b α : ℝ} (ha : 0 ≤ a) (hl : bMinus a K ≤ b) (hu : b ≤ bPlus a K)
    (hα : 0 ≤ α) (hα' : α ≤ 1) {T : Torus} (X : Fin K → State T) :
    (1-α) * (gapCoefficient a b * ∑ i, (5/10^7) * shellGap (X i)) +
      α * ((K:ℝ)^2 * windowCoefficient a K b * ((5/10^7) / cap K * multiGap X)) ≤
      multiEnergy a b α X - interEnergy K a b α := by
  obtain ⟨m,_,h,k⟩ := verified
  have hpos : 0 < K := by omega
  have ht := k.both hK hn
  exact repulsive_of_rational_gaps X hpos ha hl hu hα hα'
    (fun i => stableMargin * shellGap (X i))
    (fun i _ hs hs' => (h.U_gaps (X i) hs hs').2)
    (fun i _ hs hs' => (h.W_gaps (X i) hs hs').2)
    (fun _ hs hs' => (ht.plus m X hpos hs hs').1)
    (fun _ hs hs' => (ht.minus m X hpos hs hs').1)

theorem att : Statement.Att := by
  intro K hK a ha
  obtain ⟨_,_,h,_⟩ := verified
  refine ⟨?_,fun b => (attractive_critical (b := b) hK ha).2.1,
    fun b => (attractive_critical (b := b) hK ha).2.2.1,
    (attractive_critical (b := 0) hK ha).2.2.2⟩
  intro α hlo hhi
  have hp := Attractive.kappa_pos hK hlo hhi
  exact ⟨Attractive.threshold_gt ha hp,Attractive.threshold_zero K α,
    fun _ hb => h.attractive ha hK hlo hhi hb⟩

/-- Section 6.2, including the endpoint of the single-component window. -/
theorem contact {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ b₁ a) {T : Torus} (u : State T) :
    let d := cellAvg T.ω (fun z => density u z^2) - theta triTorus (G 1)
    0 ≤ d ∧ d ≤ Contact.sharpM / (epsilon₀ * gapCoefficient a b) *
      (energy a b u - theta triTorus (w a b)) := by
  obtain ⟨_,_,h,_⟩ := verified
  exact h.contact_cell_average negative_enclosure ha hb u

/-- The estimate of Yu, Theorem 2, for all compatible periods and holonomies. -/
theorem contact_rigidity {T : Torus} (hc : Compatible T) (u : State T) :
    1/10^201 * (√beta * reciprocalMinimum T)^4 * triangularDist u^2 ≤
      cellAvg T.ω (fun z => density u z^2) - theta triTorus (G 1) := by
  obtain ⟨_,_,h,_⟩ := verified
  exact h.quantitative_contact hc u

/-- Yu's equation (2) for each nonzero vector of the prescribed holonomy. -/
theorem projective_rigidity {T : Torus} {p : T.Phase} {r : ℂ} {hr : ‖r‖ = 1}
    (hc : T.Subperiod (triRot r hr)) (x : Sp p) (hx : x ≠ 0) :
    let u := representative x hx
    let d := triangularDist u
    let n := periodExponent hc (triRot_N r hr)
    IsLeast {a : ℝ | ∃ v ∈ triangularFamily u.phase, ∃ c : ℂ, ‖c‖ = 1 ∧
      a = ‖u.u - c • v‖} d ∧
    (1/10^201 * (T.N:ℝ)⁻¹^4 * d^2 ≤ 1/10^201 * (n:ℝ)⁻¹^4 * d^2) ∧
    (1/10^201 * (n:ℝ)⁻¹^4 * d^2 ≤ 1/10^201 * (√beta * reciprocalMinimum T)^4 * d^2) ∧
    (1/10^201 * (√beta * reciprocalMinimum T)^4 * d^2 ≤ abrikosovRatio x - theta triTorus (G 1)) ∧
    (abrikosovRatio x = theta triTorus (G 1) ↔ Triangular u) := by
  obtain ⟨_,_,h,_⟩ := verified
  exact h.ray_bound hc x hx

theorem quantitative_distance {T : Torus} (hc : Compatible T) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ b₁ a) (u : State T) :
    1/10^201 * epsilon₀ * gapCoefficient a b * (√beta * reciprocalMinimum T)^4 /
      Contact.sharpM * triangularDist u^2 ≤ energy a b u - theta triTorus (w a b) ∧
    ∃ v ∈ triangularFamily u.phase,
      1/10^201 * epsilon₀ * gapCoefficient a b * (√beta * reciprocalMinimum T)^4 /
        Contact.sharpM * cellAvg T.ω (fun z => ‖u.u.fn z - v.fn z‖^2) ≤
          energy a b u - theta triTorus (w a b) := by
  obtain ⟨_,_,h,_⟩ := verified
  exact ⟨h.quantitative_transfer negative_enclosure hc ha hb u,
    h.quantitative_closest negative_enclosure hc ha hb u⟩

theorem compact_tests {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ b₁ a)
    {S : ℕ → Torus} (u : ∀ n, State (S n))
    (he : Tendsto (fun n => energy a b (u n) - theta triTorus (w a b)) atTop (𝓝 0))
    (φ : ℝ → ℝ) (hs : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun i => spectrum (u i) (fun x => φ (beta*x))) atTop
      (𝓝 (theta triTorus (fun x => φ (beta*x)))) := by
  obtain ⟨I⟩ := Bounds.negative_inverse
  exact compact_test_tendsto I u (node_limit ha hb u he) φ hs hc

end Vortex.Paper
end
