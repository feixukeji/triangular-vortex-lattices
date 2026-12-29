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

def edge0M : Batch := read (edgeFactor% false false)
theorem edge0M_valid : ValidRows edge0M (endpoint RB.zero false) := by
  decide +kernel

def edge0P : Batch := read (edgeFactor% false true)
theorem edge0P_valid : ValidRows edge0P (endpoint RB.zero true) := by
  decide +kernel

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
