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

theorem upper4Section0 : slice (pairRow .upper (RB.ofInt 4) (upperB (RB.ofInt 4))) 0 8 := by decide +kernel

theorem upper4Section8 : slice (pairRow .upper (RB.ofInt 4) (upperB (RB.ofInt 4))) 8 8 := by decide +kernel

theorem upper4Section16 : slice (pairRow .upper (RB.ofInt 4) (upperB (RB.ofInt 4))) 16 8 := by decide +kernel

theorem upper4Section24 : slice (pairRow .upper (RB.ofInt 4) (upperB (RB.ofInt 4))) 24 8 := by decide +kernel

theorem upper4Section32 : slice (pairRow .upper (RB.ofInt 4) (upperB (RB.ofInt 4))) 32 8 := by decide +kernel

theorem upper4Section40 : slice (pairRow .upper (RB.ofInt 4) (upperB (RB.ofInt 4))) 40 8 := by decide +kernel

theorem upper4Section48 : slice (pairRow .upper (RB.ofInt 4) (upperB (RB.ofInt 4))) 48 8 := by decide +kernel

theorem upper4Section56 : slice (pairRow .upper (RB.ofInt 4) (upperB (RB.ofInt 4))) 56 8 := by decide +kernel

theorem upper4Section64 : slice (pairRow .upper (RB.ofInt 4) (upperB (RB.ofInt 4))) 64 8 := by decide +kernel

theorem upper4Section72 : slice (pairRow .upper (RB.ofInt 4) (upperB (RB.ofInt 4))) 72 6 := by decide +kernel

theorem upper4All : allRows .upper (pairRow .upper (RB.ofInt 4) (upperB (RB.ofInt 4))) := by
  have h0 := firstSlice upper4Section0
  have h1 := appendSlice h0 upper4Section8
  have h2 := appendSlice h1 upper4Section16
  have h3 := appendSlice h2 upper4Section24
  have h4 := appendSlice h3 upper4Section32
  have h5 := appendSlice h4 upper4Section40
  have h6 := appendSlice h5 upper4Section48
  have h7 := appendSlice h6 upper4Section56
  have h8 := appendSlice h7 upper4Section64
  have h9 := appendSlice h8 upper4Section72
  exact h9

end Packing

end Rows
end Vortex.Repulsive
end
