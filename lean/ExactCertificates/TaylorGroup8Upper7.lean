import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets8

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center8
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsUpper7 : ℕ → Bool :=
  Strict.directTests .upper (RB.ofInt 7) (upperB (RB.ofInt 7))
    upper7M minusJets upper7P plusJets 8

private theorem testsUpper7_0 : allUpto testsUpper7 12 := by decide +kernel
private theorem testsUpper7_12 : slice testsUpper7 12 12 := by decide +kernel
private theorem testsUpper7_24 : slice testsUpper7 24 12 := by decide +kernel
private theorem testsUpper7_36 : slice testsUpper7 36 12 := by decide +kernel
private theorem testsUpper7_48 : slice testsUpper7 48 12 := by decide +kernel
private theorem testsUpper7_60 : slice testsUpper7 60 12 := by decide +kernel
private theorem testsUpper7_72 : slice testsUpper7 72 7 := by decide +kernel

private theorem testsUpper7_all : allUpto testsUpper7 79 := by
  have h12 := appendSlice testsUpper7_0 testsUpper7_12
  have h24 := appendSlice h12 testsUpper7_24
  have h36 := appendSlice h24 testsUpper7_36
  have h48 := appendSlice h36 testsUpper7_48
  have h60 := appendSlice h48 testsUpper7_60
  have h72 := appendSlice h60 testsUpper7_72
  exact h72

private def dualUpper7 : ℕ → Bool :=
  Strict.dualTests .upper (RB.ofInt 7) (upperB (RB.ofInt 7))
    upper7M minusJets upper7P plusJets 8

private theorem dualUpper7_0 : allUpto dualUpper7 20 := by decide +kernel
private theorem dualUpper7_20 : slice dualUpper7 20 20 := by decide +kernel
private theorem dualUpper7_40 : slice dualUpper7 40 20 := by decide +kernel
private theorem dualUpper7_60 : slice dualUpper7 60 19 := by decide +kernel

private theorem dualUpper7_all : allUpto dualUpper7 79 := by
  have h20 := appendSlice dualUpper7_0 dualUpper7_20
  have h40 := appendSlice h20 dualUpper7_40
  have h60 := appendSlice h40 dualUpper7_60
  exact h60

theorem upper7 : pair .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) false) (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) true) upper7M minusJets upper7P plusJets 8 := by
  exact Strict.checkPair testsUpper7_all dualUpper7_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center8
