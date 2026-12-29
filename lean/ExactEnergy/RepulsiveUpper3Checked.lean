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

theorem upper3Section0 : slice (pairRow .upper (RB.ofInt 3) (upperB (RB.ofInt 3))) 0 8 := by decide +kernel

theorem upper3Section8 : slice (pairRow .upper (RB.ofInt 3) (upperB (RB.ofInt 3))) 8 8 := by decide +kernel

theorem upper3Section16 : slice (pairRow .upper (RB.ofInt 3) (upperB (RB.ofInt 3))) 16 8 := by decide +kernel

theorem upper3Section24 : slice (pairRow .upper (RB.ofInt 3) (upperB (RB.ofInt 3))) 24 8 := by decide +kernel

theorem upper3Section32 : slice (pairRow .upper (RB.ofInt 3) (upperB (RB.ofInt 3))) 32 8 := by decide +kernel

theorem upper3Section40 : slice (pairRow .upper (RB.ofInt 3) (upperB (RB.ofInt 3))) 40 8 := by decide +kernel

theorem upper3Section48 : slice (pairRow .upper (RB.ofInt 3) (upperB (RB.ofInt 3))) 48 8 := by decide +kernel

theorem upper3Section56 : slice (pairRow .upper (RB.ofInt 3) (upperB (RB.ofInt 3))) 56 8 := by decide +kernel

theorem upper3Section64 : slice (pairRow .upper (RB.ofInt 3) (upperB (RB.ofInt 3))) 64 8 := by decide +kernel

theorem upper3Section72 : slice (pairRow .upper (RB.ofInt 3) (upperB (RB.ofInt 3))) 72 6 := by decide +kernel

theorem upper3All : allRows .upper (pairRow .upper (RB.ofInt 3) (upperB (RB.ofInt 3))) := by
  have h0 := firstSlice upper3Section0
  have h1 := appendSlice h0 upper3Section8
  have h2 := appendSlice h1 upper3Section16
  have h3 := appendSlice h2 upper3Section24
  have h4 := appendSlice h3 upper3Section32
  have h5 := appendSlice h4 upper3Section40
  have h6 := appendSlice h5 upper3Section48
  have h7 := appendSlice h6 upper3Section56
  have h8 := appendSlice h7 upper3Section64
  have h9 := appendSlice h8 upper3Section72
  exact h9

end Packing

end Rows
end Vortex.Repulsive
end
