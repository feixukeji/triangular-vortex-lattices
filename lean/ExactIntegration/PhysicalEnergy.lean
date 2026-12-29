import ExactIntegration.PhysicalNormalization
import ExactIntegration.Scattering
import ExactFourier.StabilityConclusion

/-!
# Physical energies of arbitrary torus states

A positive zero-momentum multiplier rescales the complete energy sum.
The square crossing and the collapse criterion hold directly for this
physical energy. The ground-state application uses the two scalar Fourier
checks via the same hypothesis as the dimensionless theorem.
-/

open SQ SQ.Torus
open TriangularVortexLattices.ExactEnergy
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real
noncomputable section
namespace Vortex

structure PhysicalParameters where
  hbar : ℝ
  mass : ℝ
  ℓz : ℝ
  ℓB : ℝ
  aS : ℝ
  d : ℝ
  hbar_pos : 0 < hbar
  mass_pos : 0 < mass
  axial_pos : 0 < ℓz
  magnetic_pos : 0 < ℓB
  interaction_pos : 0 < aS + 2*d

namespace PhysicalParameters
variable (P : PhysicalParameters) {T : Torus}

def a := physicalA P.ℓz P.ℓB
def b := physicalB P.a P.aS P.d
def scale := physicalScale P.hbar P.mass P.ℓz P.aS P.d

theorem a_pos : 0 < P.a :=
  div_pos (mul_pos (by positivity) P.axial_pos) P.magnetic_pos

theorem scale_pos : 0 < P.scale :=
  physicalScale_pos P.hbar_pos P.mass_pos P.axial_pos P.interaction_pos

/-- Kernel evaluated at a planar wave number in flux-area units. -/
def interaction (r : ℝ) :=
  projectedMultiplier P.hbar P.mass P.ℓz P.aS P.d (2*π*r/(√(2*π)*P.ℓB))

theorem interaction_eq {r : ℝ} (hr : 0 ≤ r) :
    P.interaction r = P.scale * (1-P.b * F P.a r) := by
  rw [mul_comm]
  exact (div_eq_iff P.scale_pos.ne').mp (projectedMultiplier_scaled P.hbar_pos P.mass_pos
    P.axial_pos P.magnetic_pos P.interaction_pos hr)

def projectedEnergy (u : State T) :=
  ∑' k : Label, P.interaction ‖freq T k‖ * ‖rhoHat u k‖^2

theorem projectedEnergy_hasSum (u : State T) :
    HasSum (fun k : Label => P.interaction ‖freq T k‖ * ‖rhoHat u k‖^2)
      (P.scale * energy P.a P.b u) := by
  refine ((summable_energy u P.a_pos.le P.b).hasSum.mul_left P.scale).congr_fun fun k => ?_
  rw [P.interaction_eq (norm_nonneg _), mul_assoc]

theorem projectedEnergy_eq (u : State T) :
    P.projectedEnergy u = P.scale * energy P.a P.b u :=
  (P.projectedEnergy_hasSum u).tsum_eq

/-- Either sign of d, with the scattering and thickness criteria of Theorem 2. -/
def Guaranteed : Prop :=
  P.d ≤ 0 ∨ (0 < P.d ∧ scatteringBoundary P.a (b₁ P.a) ≤ P.aS / P.d) ∨
  (0 ≤ P.aS ∧ P.a ≤ criticalThickness) ∨ (0 ≤ P.aS ∧ P.ℓz / P.ℓB ≤ 0.5995) ∨
  P.d ≤ P.aS

theorem guaranteed_le (h : P.Guaranteed) : P.b ≤ b₁ P.a := by
  rcases h with h | ⟨hd,hs⟩ | ⟨hs,ha⟩ | ⟨hs,hr⟩ | h
  · exact (physicalB_lt_b₁_of_nonpos P.a_pos.le h P.interaction_pos).le
  · exact (physicalB_le_iff hd P.interaction_pos (b₁_pos P.a_pos.le)).mpr hs
  · exact physicalB_le_b₁_of_nonneg P.a_pos.le hs P.interaction_pos ha
  · exact physicalB_le_b₁_of_length_ratio P.axial_pos.le P.magnetic_pos hs P.interaction_pos hr
  · exact (physicalB_lt_b₁_of_ge_d P.a_pos.le h P.interaction_pos).le

theorem triangular_phase {I : FiniteInverse (-1)} (h : Repulsive.SingleChecks I)
    (hp : P.Guaranteed) (u : State T) (t : State triTorus) :
    P.projectedEnergy t ≤ P.projectedEnergy u ∧
      (P.projectedEnergy u = P.projectedEnergy t ↔ Triangular u) ∧
      (P.projectedEnergy u = P.projectedEnergy t ↔
        ∃ r x c : ℂ, ‖r‖ = 1 ∧ ‖c‖ = 1 ∧
          (fun z => u.u.fn (r*z)) = c • magTrans x t.u.fn) := by
  rw [P.projectedEnergy_eq, P.projectedEnergy_eq, mul_le_mul_iff_right₀ P.scale_pos,
      mul_right_inj' P.scale_pos.ne', triangular_energy _ _ t (triangular_on_triTorus t)]
  have h₁ := h.ground_state P.a_pos.le (P.guaranteed_le hp) u
  exact ⟨h₁.1,h₁.2,h₁.2.trans (triangular_iff_orbit u t)⟩

theorem square_crossing (hd : 0 < P.d) (s : State squareTorus) (t : State triTorus) :
    (P.projectedEnergy s < P.projectedEnergy t ↔
      P.aS/P.d < scatteringBoundary P.a (b₂ P.a)) ∧
    (P.projectedEnergy s = P.projectedEnergy t ↔
      P.aS/P.d = scatteringBoundary P.a (b₂ P.a)) := by
  rw [P.projectedEnergy_eq, P.projectedEnergy_eq, mul_lt_mul_iff_right₀ P.scale_pos,
    mul_right_inj' P.scale_pos.ne']
  exact physical_square_crossing s t P.a_pos.le hd P.interaction_pos

theorem square_zero_scattering (hd : 0 < P.d) (hs : P.aS = 0)
    (s : State squareTorus) (t : State triTorus) :
    P.projectedEnergy s < P.projectedEnergy t ↔ criticalThickness₂ < P.a := by
  rw [P.projectedEnergy_eq, P.projectedEnergy_eq, mul_lt_mul_iff_right₀ P.scale_pos, b, hs]
  exact physical_square_zero_scattering_iff s t P.a_pos.le hd

def energySet : Set ℝ := {e | ∃ (T : Torus) (u : State T), P.projectedEnergy u = e}

theorem boundedBelow_iff : BddBelow P.energySet ↔ P.b ≤ collapseThreshold P.a := by
  rw [← boundedBelow_iff_le_collapse P.a_pos.le]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c/P.scale,?_⟩
    rintro _ ⟨T,u,rfl⟩
    rw [div_le_iff₀ P.scale_pos,mul_comm,← P.projectedEnergy_eq]
    exact hc ⟨T,u,rfl⟩
  · rintro ⟨c,hc⟩
    refine ⟨P.scale*c,?_⟩
    rintro _ ⟨T,u,rfl⟩
    rw [P.projectedEnergy_eq,mul_le_mul_iff_right₀ P.scale_pos]
    exact hc ⟨T,u,rfl⟩

theorem scattering_boundedBelow_iff (hd : 0 < P.d) :
    BddBelow P.energySet ↔ scatteringBoundary P.a (collapseThreshold P.a) ≤ P.aS / P.d :=
  P.boundedBelow_iff.trans (physicalB_le_iff hd P.interaction_pos (collapseThreshold_pos P.a))

theorem scattering_endpoint (hd : 0 < P.d)
    (hs : P.aS / P.d = scatteringBoundary P.a (collapseThreshold P.a)) :
    IsGLB P.energySet 0 ∧ 0 ∉ P.energySet := by
  have he : P.b = collapseThreshold P.a :=
    (physicalB_eq_iff hd P.interaction_pos (collapseThreshold_pos P.a)).mpr hs
  have hpos : ∀ e ∈ P.energySet, 0 < e := by
    rintro e ⟨T,u,rfl⟩
    rw [P.projectedEnergy_eq,he]
    exact mul_pos P.scale_pos (energy_pos_at_collapse u P.a_pos.le)
  refine ⟨⟨fun e h => (hpos e h).le, ?_⟩, fun h => (hpos 0 h).false⟩
  intro c hc
  have hu : c/P.scale ≤ 0 := by
    apply (isGLB_at_collapse P.a_pos.le).2
    rintro e ⟨T,u,rfl⟩
    rw [div_le_iff₀ P.scale_pos,mul_comm,← he,← P.projectedEnergy_eq]
    exact hc ⟨T,u,rfl⟩
  simpa only [zero_mul] using (div_le_iff₀ P.scale_pos).mp hu

end PhysicalParameters
end Vortex
