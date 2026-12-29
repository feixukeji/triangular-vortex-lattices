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

theorem plusSection0 : slice (scalarRow .plus) 0 8 := by decide +kernel

theorem plusSection8 : slice (scalarRow .plus) 8 8 := by decide +kernel

theorem plusSection16 : slice (scalarRow .plus) 16 8 := by decide +kernel

theorem plusSection24 : slice (scalarRow .plus) 24 8 := by decide +kernel

theorem plusSection32 : slice (scalarRow .plus) 32 8 := by decide +kernel

theorem plusSection40 : slice (scalarRow .plus) 40 8 := by decide +kernel

theorem plusSection48 : slice (scalarRow .plus) 48 8 := by decide +kernel

theorem plusSection56 : slice (scalarRow .plus) 56 8 := by decide +kernel

theorem plusSection64 : slice (scalarRow .plus) 64 8 := by decide +kernel

theorem plusSection72 : slice (scalarRow .plus) 72 8 := by decide +kernel

theorem plusSection80 : slice (scalarRow .plus) 80 3 := by decide +kernel

theorem plusAll : allRows .plus (scalarRow .plus) := by
  have h0 := firstSlice plusSection0
  have h1 := appendSlice h0 plusSection8
  have h2 := appendSlice h1 plusSection16
  have h3 := appendSlice h2 plusSection24
  have h4 := appendSlice h3 plusSection32
  have h5 := appendSlice h4 plusSection40
  have h6 := appendSlice h5 plusSection48
  have h7 := appendSlice h6 plusSection56
  have h8 := appendSlice h7 plusSection64
  have h9 := appendSlice h8 plusSection72
  have h10 := appendSlice h9 plusSection80
  exact h10

end Packing

end Rows
end Vortex.Repulsive
end
