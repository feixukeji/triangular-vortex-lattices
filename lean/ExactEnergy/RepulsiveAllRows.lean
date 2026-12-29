import ExactEnergy.RepulsiveMinusChecked
import ExactEnergy.RepulsivePlusChecked
import ExactEnergy.RepulsiveUpper3Checked
import ExactEnergy.RepulsiveLower3Checked
import ExactEnergy.RepulsiveUpper4Checked
import ExactEnergy.RepulsiveLower4Checked
import ExactEnergy.RepulsiveUpper7Checked
import ExactEnergy.RepulsiveLower7Checked
section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical
namespace Vortex.Repulsive
namespace Rows
open Elimination SQC Bounds
variable {z σ d a t : ℝ}

open Compact
namespace Packing
set_option maxRecDepth 14000
set_option maxHeartbeats 18000000

theorem edgeLeft : edgeRow RB.zero := by decide +kernel

theorem edgeRightCheck : edgeRow (RB.ofFrac 1 30) := by decide +kernel

theorem rowTests : RowTests :=
  ⟨minusAll, plusAll, ⟨upper3All, lower3All⟩, ⟨upper4All, lower4All⟩,
    ⟨upper7All, lower7All⟩, edgeLeft, edgeRightCheck⟩

end Packing

end Rows
end Vortex.Repulsive
end
