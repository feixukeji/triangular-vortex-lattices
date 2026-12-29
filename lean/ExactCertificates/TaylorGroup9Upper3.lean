import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets9

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center9
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsUpper3 : ℕ → Bool :=
  Strict.directTests .upper (RB.ofInt 3) (upperB (RB.ofInt 3))
    upper3M minusJets upper3P plusJets 9

private theorem testsUpper3_0 : allUpto testsUpper3 12 := by decide +kernel
private theorem testsUpper3_12 : slice testsUpper3 12 12 := by decide +kernel
private theorem testsUpper3_24 : slice testsUpper3 24 12 := by decide +kernel
private theorem testsUpper3_36 : slice testsUpper3 36 12 := by decide +kernel
private theorem testsUpper3_48 : slice testsUpper3 48 12 := by decide +kernel
private theorem testsUpper3_60 : slice testsUpper3 60 12 := by decide +kernel
private theorem testsUpper3_72 : slice testsUpper3 72 7 := by decide +kernel

private theorem testsUpper3_all : allUpto testsUpper3 79 := by
  have h12 := appendSlice testsUpper3_0 testsUpper3_12
  have h24 := appendSlice h12 testsUpper3_24
  have h36 := appendSlice h24 testsUpper3_36
  have h48 := appendSlice h36 testsUpper3_48
  have h60 := appendSlice h48 testsUpper3_60
  have h72 := appendSlice h60 testsUpper3_72
  exact h72

private def dualUpper3 : ℕ → Bool :=
  Strict.dualTests .upper (RB.ofInt 3) (upperB (RB.ofInt 3))
    upper3M minusJets upper3P plusJets 9

private theorem dualUpper3_0 : allUpto dualUpper3 20 := by decide +kernel
private theorem dualUpper3_20 : slice dualUpper3 20 20 := by decide +kernel
private theorem dualUpper3_40 : slice dualUpper3 40 20 := by decide +kernel
private theorem dualUpper3_60 : slice dualUpper3 60 19 := by decide +kernel

private theorem dualUpper3_all : allUpto dualUpper3 79 := by
  have h20 := appendSlice dualUpper3_0 dualUpper3_20
  have h40 := appendSlice h20 dualUpper3_40
  have h60 := appendSlice h40 dualUpper3_60
  exact h60

theorem upper3 : pair .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) false) (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) true) upper3M minusJets upper3P plusJets 9 := by
  exact Strict.checkPair testsUpper3_all dualUpper3_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center9
