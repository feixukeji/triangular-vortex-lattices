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

def lower3M : Batch := read (solutionFactor% lower 3 false)
theorem lower3M_valid : ValidRows lower3M
    (ofTable (signedRows .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) false)) := by
  decide +kernel

def lower3P : Batch := read (solutionFactor% lower 3 true)
theorem lower3P_valid : ValidRows lower3P
    (ofTable (signedRows .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) true)) := by
  decide +kernel

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
