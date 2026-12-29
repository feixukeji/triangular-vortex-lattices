import ExactIntegration.CellDistance
import ExactIntegration.SharpContact
import ExactFourier.NodeDistance

/-!
# Quantitative transfer on compatible tori

The first-shell and joint-eigenline estimates give the contact inequality
of Yu, Theorem 2. The same phase space is used for the dipolar comparison.
-/

noncomputable section
open SQ SQ.Torus
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real
namespace Vortex

set_option maxHeartbeats 560000

variable {T : Torus}

theorem reciprocal_separated (T : Torus) :
    Rigidity.Separated T (√beta * reciprocalMinimum T) := by
  intro k hk
  have hm : freq T k ∈ freq T '' {i | i ≠ 0} := ⟨k,hk,rfl⟩
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  simpa only [dist_zero_left,reciprocalMinimum,freq_norm] using
    Metric.infDist_le_dist_of_mem (x := (0:ℂ)) hm

theorem node_distance (I : FiniteInverse (-1)) (hc : Compatible T) (u : State T) :
    (√beta * reciprocalMinimum T)^4 * triangularDist u^2 ≤ 10^181 * nodeGap u := by
  have hs := mul_pos (Real.sqrt_pos.mpr beta_pos) (reciprocalMinimum_pos T)
  obtain ⟨v,hv,ht,hd⟩ := distance_from_nodes I hc u hs (reciprocal_separated T)
  have hv' : v ∈ triangularFamily u.phase := ⟨hv,ht⟩
  have hl := Metric.infDist_le_dist_of_mem (x := u.u) hv'
  rw [dist_eq_norm] at hl
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hl 2)
    (pow_nonneg hs.le 4)).trans hd

namespace Repulsive.SingleChecks
variable {I : FiniteInverse (-1)} (h : SingleChecks I) {a b : ℝ}

include h in
theorem quantitative_contact (hc : Compatible T) (u : State T) :
    1/10^201 * (√beta * reciprocalMinimum T)^4 * triangularDist u^2 ≤
      cellAvg T.ω (fun z => density u z^2) - theta triTorus (G 1) := by
  have hl : epsilon₀ * nodeGap u ≤ deficit u (G 1) :=
    contact_of_U u (fun _ hs ht => (h.U_gaps u hs ht).1)
  simp only [deficit,contact_parseval,← sq] at hl
  apply le_trans _ hl
  rw [mul_assoc]
  unfold epsilon₀
  linarith only [node_distance I hc u,nodeGap_nonneg u]

include h in
/-- Transfer the quantitative contact estimate, with the same boundary
phases, to the dipole problem all the way to the endpoint b₁. -/
theorem quantitative_transfer (hm : NegativeEnclosure) (hc : Compatible T)
    (ha : 0 ≤ a) (hb : b ≤ b₁ a) (u : State T) :
    1/10^201 * epsilon₀ * gapCoefficient a b * (√beta * reciprocalMinimum T)^4 /
      Contact.sharpM * triangularDist u^2 ≤ energy a b u - theta triTorus (w a b) := by
  have hp : 0 < epsilon₀ * gapCoefficient a b :=
    mul_pos (by norm_num [epsilon₀]) (gap_coefficient_pos ha hb)
  have hM := Contact.sharpM_pos
  have h₁ := (h.quantitative_contact hc u).trans (h.contact_cell_average hm ha hb u).2
  have h₂ := mul_le_mul_of_nonneg_left h₁ (div_pos hp hM).le
  rw [← mul_assoc (epsilon₀ * gapCoefficient a b / Contact.sharpM) (Contact.sharpM / _),
    div_mul_div_cancel₀ hM.ne',div_self hp.ne',one_mul] at h₂
  exact le_trans (le_of_eq (by ring)) h₂

include h in
theorem quantitative_closest (hm : NegativeEnclosure) (hc : Compatible T)
    (ha : 0 ≤ a) (hb : b ≤ b₁ a) (u : State T) :
    ∃ v ∈ triangularFamily u.phase,
      1/10^201 * epsilon₀ * gapCoefficient a b * (√beta * reciprocalMinimum T)^4 /
        Contact.sharpM * cellAvg T.ω (fun z => ‖u.u.fn z - v.fn z‖^2) ≤
          energy a b u - theta triTorus (w a b) := by
  obtain ⟨v,hv,he⟩ := h.triangularDist_attained hc u
  refine ⟨v,hv,?_⟩
  rw [← he]
  exact h.quantitative_transfer hm hc ha hb u

end Repulsive.SingleChecks
end Vortex
end

