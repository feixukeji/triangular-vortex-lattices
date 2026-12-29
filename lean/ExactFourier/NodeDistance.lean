import ExactFourier.AdaptiveWidth
import ExactFourier.BandMass

/-!
# Quantitative rigidity from the node defect

The separation scale is the shortest reciprocal length in triangular units.
The first application of the annulus estimate selects a compatible orientation;
the second controls the translation loss at the scale required for the
joint eigenline estimate. This uses no restriction on the shape of the cell.
-/

open SQ SQ.Torus
open TriangularVortexLattices.ExactCertificates.Interpolation

namespace Vortex
open Rigidity

theorem distance_from_nodes (I : FiniteInverse (-1)) {T : Torus}
    (hc : Compatible T) (u : State T) {s : ℝ} (hs : 0 < s) (hmin : Separated T s) :
    ∃ (v : Sp u.phase) (hv : ‖v‖ = 1), Triangular (State.mk u.phase v hv) ∧
      s^4 * ‖u.u-v‖^2 ≤ 10^181 * nodeGap u := by
  rcases le_total (s^4) (10^180 * nodeGap u) with hl|hl
  · exact large_gap u hc hl
  have hs' : s ≤ 1 := by
    have hn : (1:ℝ) ≤ T.N := by exact_mod_cast T.N_pos
    have hh := (le_mul_of_one_le_left (sq_nonneg s) hn).trans (flux_bound hc hmin hs)
    nlinarith
  obtain ⟨S,hS,hlo⟩ := band_mass I u (by positivity : 0 < s^2 / 1000) (by nlinarith)
  obtain ⟨a,b,hf,hd⟩ := select_frame u hc hs hs' hmin hl S hS
    (narrow_mass hs (nodeGap_nonneg u) hl hlo)
  apply frame_distance u hs hmin hf
  rcases (loss_bounds u hf).1.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact mul_nonneg (by norm_num) (nodeGap_nonneg u)
  obtain ⟨w,hw,hw',hwidth,hgain⟩ := choose_width hs h (nodeGap_nonneg u) hl
  obtain ⟨V,hV,hm⟩ := band_mass I u hw (by linarith)
  exact hgain _ hm (loss_upper u hs hs' hmin hl hf hd hw.le hw' hwidth V hV)

end Vortex
