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

def lower4M : Batch := read (solutionFactor% lower 4 false)
theorem lower4M_valid : ValidRows lower4M
    (ofTable (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) false)) := by
  decide +kernel

def lower4P : Batch := read (solutionFactor% lower 4 true)
theorem lower4P_valid : ValidRows lower4P
    (ofTable (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) true)) := by
  decide +kernel

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
