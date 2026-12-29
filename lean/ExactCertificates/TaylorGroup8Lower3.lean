import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets8

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center8
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsLower3 : ℕ → Bool :=
  Strict.directTests .lower (RB.ofInt 3) (lowerB (RB.ofInt 3))
    lower3M minusJets lower3P plusJets 8

private theorem testsLower3_0 : allUpto testsLower3 12 := by decide +kernel
private theorem testsLower3_12 : slice testsLower3 12 12 := by decide +kernel
private theorem testsLower3_24 : slice testsLower3 24 12 := by decide +kernel
private theorem testsLower3_36 : slice testsLower3 36 12 := by decide +kernel
private theorem testsLower3_48 : slice testsLower3 48 12 := by decide +kernel
private theorem testsLower3_60 : slice testsLower3 60 12 := by decide +kernel
private theorem testsLower3_72 : slice testsLower3 72 7 := by decide +kernel

private theorem testsLower3_all : allUpto testsLower3 79 := by
  have h12 := appendSlice testsLower3_0 testsLower3_12
  have h24 := appendSlice h12 testsLower3_24
  have h36 := appendSlice h24 testsLower3_36
  have h48 := appendSlice h36 testsLower3_48
  have h60 := appendSlice h48 testsLower3_60
  have h72 := appendSlice h60 testsLower3_72
  exact h72

private def dualLower3 : ℕ → Bool :=
  Strict.dualTests .lower (RB.ofInt 3) (lowerB (RB.ofInt 3))
    lower3M minusJets lower3P plusJets 8

private theorem dualLower3_0 : allUpto dualLower3 20 := by decide +kernel
private theorem dualLower3_20 : slice dualLower3 20 20 := by decide +kernel
private theorem dualLower3_40 : slice dualLower3 40 20 := by decide +kernel
private theorem dualLower3_60 : slice dualLower3 60 19 := by decide +kernel

private theorem dualLower3_all : allUpto dualLower3 79 := by
  have h20 := appendSlice dualLower3_0 dualLower3_20
  have h40 := appendSlice h20 dualLower3_40
  have h60 := appendSlice h40 dualLower3_60
  exact h60

theorem lower3 : pair .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) (signedRows .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) false) (signedRows .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) true) lower3M minusJets lower3P plusJets 8 := by
  exact Strict.checkPair testsLower3_all dualLower3_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center8
