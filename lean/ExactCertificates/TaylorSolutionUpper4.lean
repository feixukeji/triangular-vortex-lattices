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

def upper4M : Batch := read (solutionFactor% upper 4 false)
theorem upper4M_valid : ValidRows upper4M
    (ofTable (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) false)) := by
  decide +kernel

def upper4P : Batch := read (solutionFactor% upper 4 true)
theorem upper4P_valid : ValidRows upper4P
    (ofTable (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) true)) := by
  decide +kernel

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
