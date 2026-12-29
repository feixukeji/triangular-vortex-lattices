import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets9

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center9
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsUpper4 : ℕ → Bool :=
  Strict.directTests .upper (RB.ofInt 4) (upperB (RB.ofInt 4))
    upper4M minusJets upper4P plusJets 9

private theorem testsUpper4_0 : allUpto testsUpper4 12 := by decide +kernel
private theorem testsUpper4_12 : slice testsUpper4 12 12 := by decide +kernel
private theorem testsUpper4_24 : slice testsUpper4 24 12 := by decide +kernel
private theorem testsUpper4_36 : slice testsUpper4 36 12 := by decide +kernel
private theorem testsUpper4_48 : slice testsUpper4 48 12 := by decide +kernel
private theorem testsUpper4_60 : slice testsUpper4 60 12 := by decide +kernel
private theorem testsUpper4_72 : slice testsUpper4 72 7 := by decide +kernel

private theorem testsUpper4_all : allUpto testsUpper4 79 := by
  have h12 := appendSlice testsUpper4_0 testsUpper4_12
  have h24 := appendSlice h12 testsUpper4_24
  have h36 := appendSlice h24 testsUpper4_36
  have h48 := appendSlice h36 testsUpper4_48
  have h60 := appendSlice h48 testsUpper4_60
  have h72 := appendSlice h60 testsUpper4_72
  exact h72

private def dualUpper4 : ℕ → Bool :=
  Strict.dualTests .upper (RB.ofInt 4) (upperB (RB.ofInt 4))
    upper4M minusJets upper4P plusJets 9

private theorem dualUpper4_0 : allUpto dualUpper4 20 := by decide +kernel
private theorem dualUpper4_20 : slice dualUpper4 20 20 := by decide +kernel
private theorem dualUpper4_40 : slice dualUpper4 40 20 := by decide +kernel
private theorem dualUpper4_60 : slice dualUpper4 60 19 := by decide +kernel

private theorem dualUpper4_all : allUpto dualUpper4 79 := by
  have h20 := appendSlice dualUpper4_0 dualUpper4_20
  have h40 := appendSlice h20 dualUpper4_40
  have h60 := appendSlice h40 dualUpper4_60
  exact h60

theorem upper4 : pair .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) false) (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) true) upper4M minusJets upper4P plusJets 9 := by
  exact Strict.checkPair testsUpper4_all dualUpper4_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center9
