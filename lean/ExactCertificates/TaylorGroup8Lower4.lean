import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets8

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center8
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsLower4 : ℕ → Bool :=
  Strict.directTests .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))
    lower4M minusJets lower4P plusJets 8

private theorem testsLower4_0 : allUpto testsLower4 12 := by decide +kernel
private theorem testsLower4_12 : slice testsLower4 12 12 := by decide +kernel
private theorem testsLower4_24 : slice testsLower4 24 12 := by decide +kernel
private theorem testsLower4_36 : slice testsLower4 36 12 := by decide +kernel
private theorem testsLower4_48 : slice testsLower4 48 12 := by decide +kernel
private theorem testsLower4_60 : slice testsLower4 60 12 := by decide +kernel
private theorem testsLower4_72 : slice testsLower4 72 7 := by decide +kernel

private theorem testsLower4_all : allUpto testsLower4 79 := by
  have h12 := appendSlice testsLower4_0 testsLower4_12
  have h24 := appendSlice h12 testsLower4_24
  have h36 := appendSlice h24 testsLower4_36
  have h48 := appendSlice h36 testsLower4_48
  have h60 := appendSlice h48 testsLower4_60
  have h72 := appendSlice h60 testsLower4_72
  exact h72

private def dualLower4 : ℕ → Bool :=
  Strict.dualTests .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))
    lower4M minusJets lower4P plusJets 8

private theorem dualLower4_0 : allUpto dualLower4 20 := by decide +kernel
private theorem dualLower4_20 : slice dualLower4 20 20 := by decide +kernel
private theorem dualLower4_40 : slice dualLower4 40 20 := by decide +kernel
private theorem dualLower4_60 : slice dualLower4 60 19 := by decide +kernel

private theorem dualLower4_all : allUpto dualLower4 79 := by
  have h20 := appendSlice dualLower4_0 dualLower4_20
  have h40 := appendSlice h20 dualLower4_40
  have h60 := appendSlice h40 dualLower4_60
  exact h60

theorem lower4 : pair .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) false) (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) true) lower4M minusJets lower4P plusJets 8 := by
  exact Strict.checkPair testsLower4_all dualLower4_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center8
