import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets8

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center8
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsLower7 : ℕ → Bool :=
  Strict.directTests .lower (RB.ofInt 7) (lowerB (RB.ofInt 7))
    lower7M minusJets lower7P plusJets 8

private theorem testsLower7_0 : allUpto testsLower7 12 := by decide +kernel
private theorem testsLower7_12 : slice testsLower7 12 12 := by decide +kernel
private theorem testsLower7_24 : slice testsLower7 24 12 := by decide +kernel
private theorem testsLower7_36 : slice testsLower7 36 12 := by decide +kernel
private theorem testsLower7_48 : slice testsLower7 48 12 := by decide +kernel
private theorem testsLower7_60 : slice testsLower7 60 12 := by decide +kernel
private theorem testsLower7_72 : slice testsLower7 72 7 := by decide +kernel

private theorem testsLower7_all : allUpto testsLower7 79 := by
  have h12 := appendSlice testsLower7_0 testsLower7_12
  have h24 := appendSlice h12 testsLower7_24
  have h36 := appendSlice h24 testsLower7_36
  have h48 := appendSlice h36 testsLower7_48
  have h60 := appendSlice h48 testsLower7_60
  have h72 := appendSlice h60 testsLower7_72
  exact h72

private def dualLower7 : ℕ → Bool :=
  Strict.dualTests .lower (RB.ofInt 7) (lowerB (RB.ofInt 7))
    lower7M minusJets lower7P plusJets 8

private theorem dualLower7_0 : allUpto dualLower7 20 := by decide +kernel
private theorem dualLower7_20 : slice dualLower7 20 20 := by decide +kernel
private theorem dualLower7_40 : slice dualLower7 40 20 := by decide +kernel
private theorem dualLower7_60 : slice dualLower7 60 19 := by decide +kernel

private theorem dualLower7_all : allUpto dualLower7 79 := by
  have h20 := appendSlice dualLower7_0 dualLower7_20
  have h40 := appendSlice h20 dualLower7_40
  have h60 := appendSlice h40 dualLower7_60
  exact h60

theorem lower7 : pair .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) false) (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) true) lower7M minusJets lower7P plusJets 8 := by
  exact Strict.checkPair testsLower7_all dualLower7_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center8
