import ExactCertificates.SampleTotal
import ExactCertificates.SampleChecks

/-!
# Reconciliation of the quadrature data with the analytic matrix

The two independently assembled integers represent the sum over all 1,680
samples. Its equality with the checked sum transfers both signs and all
node and derivative coordinates to the actual integrals.
-/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Interpolation BlockData

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

theorem candidate_correct : candidateTotal = totalPair := by
  decide +kernel

theorem candidate_valid : Valid 0 1680 candidateTotal := by
  rw [candidate_correct]
  exact totalValid

theorem near_enclosure15 (plus : Bool) (i j : FinIndex)
    (hi : i.1.val < 25) (hj : j.1.val ∉ coreNodes) :
    |entry (if plus then 1 else -1) i j -
      center (centralRows plus) i j| ≤ 1/10^15 :=
  sample_enclosure candidate_valid sample_checks plus i j hi hj

end TriangularVortexLattices.ExactCertificates.Bounds
