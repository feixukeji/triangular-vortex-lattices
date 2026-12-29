import ExactEnergy.RepulsiveFastProof
import ExactCertificates.TaylorSeeds

/-!
# The finite-node seeds follow from the checked quadrature sums
-/

namespace Vortex.Repulsive.Rows.Packing
open TriangularVortexLattices.ExactCertificates

theorem seeds : Seeds :=
  fun j {_} hm {_} hi => Compact.Radial.seedZero_mem j hm hi

end Vortex.Repulsive.Rows.Packing
