import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets3

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center3
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsUpper4 : ℕ → Bool :=
  Strict.directTests .upper (RB.ofInt 4) (upperB (RB.ofInt 4))
    upper4M minusJets upper4P plusJets 3

private theorem testsUpper4_0 : allUpto testsUpper4 5 := by decide +kernel
private theorem testsUpper4_5 : slice testsUpper4 5 5 := by decide +kernel
private theorem testsUpper4_10 : slice testsUpper4 10 5 := by decide +kernel
private theorem testsUpper4_15 : slice testsUpper4 15 5 := by decide +kernel
private theorem testsUpper4_20 : slice testsUpper4 20 5 := by decide +kernel
private theorem testsUpper4_25 : slice testsUpper4 25 5 := by decide +kernel
private theorem testsUpper4_30 : slice testsUpper4 30 5 := by decide +kernel
private theorem testsUpper4_35 : slice testsUpper4 35 5 := by decide +kernel
private theorem testsUpper4_40 : slice testsUpper4 40 5 := by decide +kernel
private theorem testsUpper4_45 : slice testsUpper4 45 5 := by decide +kernel
private theorem testsUpper4_50 : slice testsUpper4 50 5 := by decide +kernel
private theorem testsUpper4_55 : slice testsUpper4 55 5 := by decide +kernel
private theorem testsUpper4_60 : slice testsUpper4 60 5 := by decide +kernel
private theorem testsUpper4_65 : slice testsUpper4 65 5 := by decide +kernel
private theorem testsUpper4_70 : slice testsUpper4 70 5 := by decide +kernel
private theorem testsUpper4_75 : slice testsUpper4 75 4 := by decide +kernel

private theorem testsUpper4_all : allUpto testsUpper4 79 := by
  have h5 := appendSlice testsUpper4_0 testsUpper4_5
  have h10 := appendSlice h5 testsUpper4_10
  have h15 := appendSlice h10 testsUpper4_15
  have h20 := appendSlice h15 testsUpper4_20
  have h25 := appendSlice h20 testsUpper4_25
  have h30 := appendSlice h25 testsUpper4_30
  have h35 := appendSlice h30 testsUpper4_35
  have h40 := appendSlice h35 testsUpper4_40
  have h45 := appendSlice h40 testsUpper4_45
  have h50 := appendSlice h45 testsUpper4_50
  have h55 := appendSlice h50 testsUpper4_55
  have h60 := appendSlice h55 testsUpper4_60
  have h65 := appendSlice h60 testsUpper4_65
  have h70 := appendSlice h65 testsUpper4_70
  have h75 := appendSlice h70 testsUpper4_75
  exact h75

private def dualUpper4 : ℕ → Bool :=
  Strict.dualTests .upper (RB.ofInt 4) (upperB (RB.ofInt 4))
    upper4M minusJets upper4P plusJets 3

private theorem dualUpper4_0 : allUpto dualUpper4 20 := by decide +kernel
private theorem dualUpper4_20 : slice dualUpper4 20 20 := by decide +kernel
private theorem dualUpper4_40 : slice dualUpper4 40 20 := by decide +kernel
private theorem dualUpper4_60 : slice dualUpper4 60 19 := by decide +kernel

private theorem dualUpper4_all : allUpto dualUpper4 79 := by
  have h20 := appendSlice dualUpper4_0 dualUpper4_20
  have h40 := appendSlice h20 dualUpper4_40
  have h60 := appendSlice h40 dualUpper4_60
  exact h60

theorem upper4 : pair .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) false) (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) true) upper4M minusJets upper4P plusJets 3 := by
  exact Strict.checkPair testsUpper4_all dualUpper4_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center3
