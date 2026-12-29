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

def upper7M : Batch := read (solutionFactor% upper 7 false)
theorem upper7M_valid : ValidRows upper7M
    (ofTable (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) false)) := by
  decide +kernel

def upper7P : Batch := read (solutionFactor% upper 7 true)
theorem upper7P_valid : ValidRows upper7P
    (ofTable (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) true)) := by
  decide +kernel

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
