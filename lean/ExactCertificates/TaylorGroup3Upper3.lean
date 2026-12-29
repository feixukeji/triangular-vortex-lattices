import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets3

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center3
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsUpper3 : ℕ → Bool :=
  Strict.directTests .upper (RB.ofInt 3) (upperB (RB.ofInt 3))
    upper3M minusJets upper3P plusJets 3

private theorem testsUpper3_0 : allUpto testsUpper3 8 := by decide +kernel
private theorem testsUpper3_8 : slice testsUpper3 8 8 := by decide +kernel
private theorem testsUpper3_16 : slice testsUpper3 16 8 := by decide +kernel
private theorem testsUpper3_24 : slice testsUpper3 24 8 := by decide +kernel
private theorem testsUpper3_32 : slice testsUpper3 32 8 := by decide +kernel
private theorem testsUpper3_40 : slice testsUpper3 40 8 := by decide +kernel
private theorem testsUpper3_48 : slice testsUpper3 48 8 := by decide +kernel
private theorem testsUpper3_56 : slice testsUpper3 56 8 := by decide +kernel
private theorem testsUpper3_64 : slice testsUpper3 64 8 := by decide +kernel
private theorem testsUpper3_72 : slice testsUpper3 72 7 := by decide +kernel

private theorem testsUpper3_all : allUpto testsUpper3 79 := by
  have h8 := appendSlice testsUpper3_0 testsUpper3_8
  have h16 := appendSlice h8 testsUpper3_16
  have h24 := appendSlice h16 testsUpper3_24
  have h32 := appendSlice h24 testsUpper3_32
  have h40 := appendSlice h32 testsUpper3_40
  have h48 := appendSlice h40 testsUpper3_48
  have h56 := appendSlice h48 testsUpper3_56
  have h64 := appendSlice h56 testsUpper3_64
  have h72 := appendSlice h64 testsUpper3_72
  exact h72

private def dualUpper3 : ℕ → Bool :=
  Strict.dualTests .upper (RB.ofInt 3) (upperB (RB.ofInt 3))
    upper3M minusJets upper3P plusJets 3

private theorem dualUpper3_0 : allUpto dualUpper3 20 := by decide +kernel
private theorem dualUpper3_20 : slice dualUpper3 20 20 := by decide +kernel
private theorem dualUpper3_40 : slice dualUpper3 40 20 := by decide +kernel
private theorem dualUpper3_60 : slice dualUpper3 60 19 := by decide +kernel

private theorem dualUpper3_all : allUpto dualUpper3 79 := by
  have h20 := appendSlice dualUpper3_0 dualUpper3_20
  have h40 := appendSlice h20 dualUpper3_40
  have h60 := appendSlice h40 dualUpper3_60
  exact h60

theorem upper3 : pair .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) false) (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) true) upper3M minusJets upper3P plusJets 3 := by
  exact Strict.checkPair testsUpper3_all dualUpper3_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center3
