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

theorem upper7Section0 : slice (pairRow .upper (RB.ofInt 7) (upperB (RB.ofInt 7))) 0 8 := by decide +kernel

theorem upper7Section8 : slice (pairRow .upper (RB.ofInt 7) (upperB (RB.ofInt 7))) 8 8 := by decide +kernel

theorem upper7Section16 : slice (pairRow .upper (RB.ofInt 7) (upperB (RB.ofInt 7))) 16 8 := by decide +kernel

theorem upper7Section24 : slice (pairRow .upper (RB.ofInt 7) (upperB (RB.ofInt 7))) 24 8 := by decide +kernel

theorem upper7Section32 : slice (pairRow .upper (RB.ofInt 7) (upperB (RB.ofInt 7))) 32 8 := by decide +kernel

theorem upper7Section40 : slice (pairRow .upper (RB.ofInt 7) (upperB (RB.ofInt 7))) 40 8 := by decide +kernel

theorem upper7Section48 : slice (pairRow .upper (RB.ofInt 7) (upperB (RB.ofInt 7))) 48 8 := by decide +kernel

theorem upper7Section56 : slice (pairRow .upper (RB.ofInt 7) (upperB (RB.ofInt 7))) 56 8 := by decide +kernel

theorem upper7Section64 : slice (pairRow .upper (RB.ofInt 7) (upperB (RB.ofInt 7))) 64 8 := by decide +kernel

theorem upper7Section72 : slice (pairRow .upper (RB.ofInt 7) (upperB (RB.ofInt 7))) 72 6 := by decide +kernel

theorem upper7All : allRows .upper (pairRow .upper (RB.ofInt 7) (upperB (RB.ofInt 7))) := by
  have h0 := firstSlice upper7Section0
  have h1 := appendSlice h0 upper7Section8
  have h2 := appendSlice h1 upper7Section16
  have h3 := appendSlice h2 upper7Section24
  have h4 := appendSlice h3 upper7Section32
  have h5 := appendSlice h4 upper7Section40
  have h6 := appendSlice h5 upper7Section48
  have h7 := appendSlice h6 upper7Section56
  have h8 := appendSlice h7 upper7Section64
  have h9 := appendSlice h8 upper7Section72
  exact h9

end Packing

end Rows
end Vortex.Repulsive
end
