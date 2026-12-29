import ExactCertificates.MatrixFinal
import ExactEnergy.RepulsiveTrial

/-! Use the certified matrices in the energy estimates for the true solutions. -/
namespace Vortex.Repulsive.Rows
open TriangularVortexLattices.ExactCertificates.Bounds

theorem close_minus : CloseMatrix (-1) false := matrix_enclosure14 false

theorem close_plus : CloseMatrix 1 true := matrix_enclosure14 true

end Vortex.Repulsive.Rows
