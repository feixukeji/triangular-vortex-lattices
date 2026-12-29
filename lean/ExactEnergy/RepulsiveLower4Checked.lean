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

theorem lower4Section0 : slice (pairRow .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))) 0 8 := by decide +kernel

theorem lower4Section8 : slice (pairRow .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))) 8 8 := by decide +kernel

theorem lower4Section16 : slice (pairRow .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))) 16 8 := by decide +kernel

theorem lower4Section24 : slice (pairRow .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))) 24 8 := by decide +kernel

theorem lower4Section32 : slice (pairRow .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))) 32 8 := by decide +kernel

theorem lower4Section40 : slice (pairRow .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))) 40 8 := by decide +kernel

theorem lower4Section48 : slice (pairRow .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))) 48 8 := by decide +kernel

theorem lower4Section56 : slice (pairRow .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))) 56 8 := by decide +kernel

theorem lower4Section64 : slice (pairRow .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))) 64 8 := by decide +kernel

theorem lower4Section72 : slice (pairRow .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))) 72 6 := by decide +kernel

theorem lower4All : allRows .lower (pairRow .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))) := by
  have h0 := firstSlice lower4Section0
  have h1 := appendSlice h0 lower4Section8
  have h2 := appendSlice h1 lower4Section16
  have h3 := appendSlice h2 lower4Section24
  have h4 := appendSlice h3 lower4Section32
  have h5 := appendSlice h4 lower4Section40
  have h6 := appendSlice h5 lower4Section48
  have h7 := appendSlice h6 lower4Section56
  have h8 := appendSlice h7 lower4Section64
  have h9 := appendSlice h8 lower4Section72
  exact h9

end Packing

end Rows
end Vortex.Repulsive
end
