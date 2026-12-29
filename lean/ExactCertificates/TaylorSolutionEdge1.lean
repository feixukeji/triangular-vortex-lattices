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

def edge1M : Batch := read (edgeFactor% true false)
theorem edge1M_valid : ValidRows edge1M (endpoint (RB.ofFrac 1 30) false) := by
  decide +kernel

def edge1P : Batch := read (edgeFactor% true true)
theorem edge1P_valid : ValidRows edge1P (endpoint (RB.ofFrac 1 30) true) := by
  decide +kernel

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
