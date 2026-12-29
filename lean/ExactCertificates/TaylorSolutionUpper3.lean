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

def upper3M : Batch := read (solutionFactor% upper 3 false)
theorem upper3M_valid : ValidRows upper3M
    (ofTable (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) false)) := by
  decide +kernel

def upper3P : Batch := read (solutionFactor% upper 3 true)
theorem upper3P_valid : ValidRows upper3P
    (ofTable (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) true)) := by
  decide +kernel

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
