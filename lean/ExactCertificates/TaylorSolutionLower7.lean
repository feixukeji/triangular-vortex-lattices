import ExactCertificates.TaylorFactors

/-!
# Certified solution factors for the compact tests
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
namespace Compact.Fast.Packets
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option Elab.async false

def lower7M : Batch := read (solutionFactor% lower 7 false)
theorem lower7M_valid : ValidRows lower7M
    (ofTable (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) false)) := by
  decide +kernel

def lower7P : Batch := read (solutionFactor% lower 7 true)
theorem lower7P_valid : ValidRows lower7P
    (ofTable (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) true)) := by
  decide +kernel

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
