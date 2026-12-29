import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets3

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center3
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsLower4 : ℕ → Bool :=
  Strict.directTests .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))
    lower4M minusJets lower4P plusJets 3

private theorem testsLower4_0 : allUpto testsLower4 8 := by decide +kernel
private theorem testsLower4_8 : slice testsLower4 8 8 := by decide +kernel
private theorem testsLower4_16 : slice testsLower4 16 8 := by decide +kernel
private theorem testsLower4_24 : slice testsLower4 24 8 := by decide +kernel
private theorem testsLower4_32 : slice testsLower4 32 8 := by decide +kernel
private theorem testsLower4_40 : slice testsLower4 40 8 := by decide +kernel
private theorem testsLower4_48 : slice testsLower4 48 8 := by decide +kernel
private theorem testsLower4_56 : slice testsLower4 56 8 := by decide +kernel
private theorem testsLower4_64 : slice testsLower4 64 8 := by decide +kernel
private theorem testsLower4_72 : slice testsLower4 72 7 := by decide +kernel

private theorem testsLower4_all : allUpto testsLower4 79 := by
  have h8 := appendSlice testsLower4_0 testsLower4_8
  have h16 := appendSlice h8 testsLower4_16
  have h24 := appendSlice h16 testsLower4_24
  have h32 := appendSlice h24 testsLower4_32
  have h40 := appendSlice h32 testsLower4_40
  have h48 := appendSlice h40 testsLower4_48
  have h56 := appendSlice h48 testsLower4_56
  have h64 := appendSlice h56 testsLower4_64
  have h72 := appendSlice h64 testsLower4_72
  exact h72

private def dualLower4 : ℕ → Bool :=
  Strict.dualTests .lower (RB.ofInt 4) (lowerB (RB.ofInt 4))
    lower4M minusJets lower4P plusJets 3

private theorem dualLower4_0 : allUpto dualLower4 20 := by decide +kernel
private theorem dualLower4_20 : slice dualLower4 20 20 := by decide +kernel
private theorem dualLower4_40 : slice dualLower4 40 20 := by decide +kernel
private theorem dualLower4_60 : slice dualLower4 60 19 := by decide +kernel

private theorem dualLower4_all : allUpto dualLower4 79 := by
  have h20 := appendSlice dualLower4_0 dualLower4_20
  have h40 := appendSlice h20 dualLower4_40
  have h60 := appendSlice h40 dualLower4_60
  exact h60

theorem lower4 : pair .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) false) (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) true) lower4M minusJets lower4P plusJets 3 := by
  exact Strict.checkPair testsLower4_all dualLower4_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center3
