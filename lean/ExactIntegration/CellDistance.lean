import ExactFourier.StabilityConclusion
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Distances to triangular states on a fixed torus

The space for the prescribed magnetic phases is finite-dimensional. Its
unit sphere is compact and the spectral energy is continuous there by
a uniformly summable Gaussian bound. Thus the minimizing set is compact,
the cell-average distance is attained and any sufficiently small energy
deficit forces distance less than a prescribed tolerance.
-/

noncomputable section
open SQ SQ.Torus Filter Set
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Topology InnerProductSpace
namespace Vortex

set_option maxHeartbeats 950000

variable {T : Torus}

/-- The first minimum of the reciprocal lattice in the Fourier convention
of the energy. The origin is excluded before taking the infimum. -/
def reciprocalMinimum (T : Torus) : ℝ :=
  Metric.infDist (0:ℂ) (freq T '' {k | k ≠ 0})

theorem reciprocalMinimum_attained (T : Torus) :
    ∃ k : Label, k ≠ 0 ∧ reciprocalMinimum T = ‖freq T k‖ := by
  let j : Label := ![1,0]
  have hj : j ≠ 0 := by
    intro he
    have h := congrFun he 0
    simp [j] at h
  let A := {k : Label | k ≠ 0 ∧ ‖freq T k‖ ≤ ‖freq T j‖}
  have hfin : A.Finite := by
    have he := (summable_G T one_pos).tendsto_cofinite_zero.eventually
      (gt_mem_nhds (G_pos 1 (sk T j)))
    refine (eventually_cofinite.mp he).subset ?_
    intro k hk
    have hx := hk.2
    rw [freq_norm,freq_norm] at hx
    have hsk : sk T k ≤ sk T j := pow_le_pow_left₀ (norm_nonneg _) hx 2
    exact not_lt.mpr (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hsk (by positivity))))
  obtain ⟨k,hk,hmin⟩ := Set.exists_min_image A (fun i => ‖freq T i‖) hfin ⟨j,hj,le_rfl⟩
  have hm : freq T k ∈ freq T '' {i | i ≠ 0} := ⟨k,hk.1,rfl⟩
  refine ⟨k,hk.1,le_antisymm ?_ ?_⟩
  · simpa only [dist_zero_left,reciprocalMinimum] using Metric.infDist_le_dist_of_mem (x := (0:ℂ)) hm
  · apply (Metric.le_infDist ⟨_,hm⟩).mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [dist_zero_left]
    rcases le_total ‖freq T i‖ ‖freq T j‖ with h | h
    · exact hmin i ⟨hi,h⟩
    · exact hk.2.trans h

theorem reciprocalMinimum_pos (T : Torus) : 0 < reciprocalMinimum T := by
  obtain ⟨k,hk,he⟩ := reciprocalMinimum_attained T
  rw [he,freq_norm]
  exact norm_pos_iff.mpr fun h => hk (ak_inj T (h.trans T.ak_zero.symm))

/-- All normalized triangular fields with the prescribed phases. -/
def triangularFamily (p : T.Phase) : Set (Sp p) :=
  {x | ∃ hx : ‖x‖ = 1, Triangular (State.mk p x hx)}

theorem triangularFamily_nonempty (p : T.Phase) (hc : Compatible T) :
    (triangularFamily p).Nonempty := (triangular_iff_compatible T p).mpr hc

def triangularDist (u : State T) : ℝ := Metric.infDist u.u (triangularFamily u.phase)

private abbrev UnitField (p : T.Phase) := {x : Sp p // ‖x‖ = 1}

private theorem unitFields_compact (p : T.Phase) : CompactSpace (UnitField p) := by
  let : ProperSpace (Sp p) := FiniteDimensional.proper ℂ _
  have hs : IsCompact {x : Sp p | ‖x‖ = 1} := by
    simpa only [Metric.sphere,dist_zero_right] using isCompact_sphere (0 : Sp p) 1
  exact isCompact_iff_compactSpace.mp hs

private theorem energy_continuous {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (p : T.Phase) :
    Continuous (fun x : UnitField p => energy a b (State.mk p x.val x.property)) := by
  simp_rw [energy_eq,spectrum]
  refine continuous_tsum (f := fun k (x : UnitField p) => w a b (sk T k) * q (State.mk p x.val x.property) k)
    ?_ (summable_w T ha b).norm ?_
  · intro k
    have hval : Continuous (fun x : UnitField p => x.val) := continuous_subtype_val
    have hU := ((rep p).U k).continuous_of_finiteDimensional.comp hval
    have hA : Continuous (fun x : UnitField p => A x.val k) := by
      simp_rw [A_def]
      exact hval.inner hU
    exact continuous_const.mul (hA.norm.pow 2)
  · intro k x
    rw [norm_mul,Real.norm_of_nonneg (q_bounds _ _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (q_bounds _ _).2

namespace Repulsive.SingleChecks
variable {I : FiniteInverse (-1)} (h : SingleChecks I) {a b : ℝ}

include h in
theorem triangularFamily_compact (p : T.Phase) : IsCompact (triangularFamily p) := by
  let := unitFields_compact p
  let A := {x : UnitField p | energy 0 0 (State.mk p x.val x.property) = theta triTorus (w 0 0)}
  have hA : IsCompact A :=
    (isClosed_eq (energy_continuous le_rfl 0 p) continuous_const).isCompact
  have he : triangularFamily p = (fun x : UnitField p => x.val) '' A := by
    ext x
    constructor
    · rintro ⟨hx,ht⟩
      exact ⟨⟨x,hx⟩,triangular_energy 0 0 _ ht,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,(h.ground_state le_rfl (b₁_pos le_rfl).le _).2.mp hy⟩
  rw [he]
  exact hA.image continuous_subtype_val

include h in
/-- A closest triangular state exists in the same phase space. -/
theorem triangularDist_attained (hc : Compatible T) (u : State T) :
    ∃ v ∈ triangularFamily u.phase,
      triangularDist u ^ 2 = cellAvg T.ω (fun z => ‖u.u.fn z - v.fn z‖ ^ 2) := by
  obtain ⟨v,hv,he⟩ := (h.triangularFamily_compact u.phase).exists_infDist_eq_dist
    (triangularFamily_nonempty _ hc) u.u
  refine ⟨v,hv,?_⟩
  rw [triangularDist,he,dist_eq_norm,norm_sq_eq_mass]
  rfl

include h in
/-- A qualitative fixed-cell conclusion with no quantitative contact input. -/
theorem fixed_cell_near (ha : 0 ≤ a) (hb : b ≤ b₁ a) (hc : Compatible T)
    (p : T.Phase) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x : Sp p) (hx : ‖x‖ = 1),
      energy a b (State.mk p x hx) - theta triTorus (w a b) < δ →
      ∃ v ∈ triangularFamily p, dist x v < ε := by
  let := unitFields_compact p
  let D (x : UnitField p) := Metric.infDist x.val (triangularFamily p)
  let E (x : UnitField p) := energy a b (State.mk p x.val x.property) - theta triTorus (w a b)
  have hD : Continuous D := (Metric.continuous_infDist_pt _).comp continuous_subtype_val
  have hE : Continuous E := (energy_continuous ha b p).sub continuous_const
  let A := {x : UnitField p | ε ≤ D x}
  have hA : IsCompact A := (isClosed_le continuous_const hD).isCompact
  have hend (x : UnitField p) (hx : x ∉ A) : ∃ v ∈ triangularFamily p, dist x.val v < ε :=
    (Metric.infDist_lt_iff (triangularFamily_nonempty p hc)).mp (lt_of_not_ge hx)
  by_cases hn : A.Nonempty
  · obtain ⟨y,hy,hmin⟩ := hA.exists_isMinOn hn hE.continuousOn
    have hpos : 0 < E y := by
      obtain ⟨hl,he⟩ := h.ground_state ha hb (State.mk p y.val y.property)
      apply sub_pos.mpr
      refine lt_of_le_of_ne hl ?_
      intro eq
      have hm : y.val ∈ triangularFamily p := ⟨y.property,he.mp eq.symm⟩
      exact hε.not_ge ((show ε ≤ D y from hy).trans_eq (Metric.infDist_zero_of_mem hm))
    refine ⟨E y,hpos,?_⟩
    intro x hx he
    change E ⟨x,hx⟩ < E y at he
    exact hend ⟨x,hx⟩ (fun hs => he.not_ge (show E y ≤ E ⟨x,hx⟩ from hmin hs))
  exact ⟨1,one_pos,fun x hx _ => hend ⟨x,hx⟩ (fun hs => hn ⟨_,hs⟩)⟩

end Repulsive.SingleChecks
end Vortex
end
