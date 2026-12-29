import ExactEnergy.RepulsiveSlices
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

theorem minusSection0 : slice (scalarRow .minus) 0 8 := by decide +kernel

theorem minusSection8 : slice (scalarRow .minus) 8 8 := by decide +kernel

theorem minusSection16 : slice (scalarRow .minus) 16 8 := by decide +kernel

theorem minusSection24 : slice (scalarRow .minus) 24 8 := by decide +kernel

theorem minusSection32 : slice (scalarRow .minus) 32 8 := by decide +kernel

theorem minusSection40 : slice (scalarRow .minus) 40 8 := by decide +kernel

theorem minusSection48 : slice (scalarRow .minus) 48 8 := by decide +kernel

theorem minusSection56 : slice (scalarRow .minus) 56 8 := by decide +kernel

theorem minusSection64 : slice (scalarRow .minus) 64 8 := by decide +kernel

theorem minusSection72 : slice (scalarRow .minus) 72 8 := by decide +kernel

theorem minusSection80 : slice (scalarRow .minus) 80 2 := by decide +kernel

theorem minusAll : allRows .minus (scalarRow .minus) := by
  have h0 := firstSlice minusSection0
  have h1 := appendSlice h0 minusSection8
  have h2 := appendSlice h1 minusSection16
  have h3 := appendSlice h2 minusSection24
  have h4 := appendSlice h3 minusSection32
  have h5 := appendSlice h4 minusSection40
  have h6 := appendSlice h5 minusSection48
  have h7 := appendSlice h6 minusSection56
  have h8 := appendSlice h7 minusSection64
  have h9 := appendSlice h8 minusSection72
  have h10 := appendSlice h9 minusSection80
  exact h10

end Packing

end Rows
end Vortex.Repulsive
end
