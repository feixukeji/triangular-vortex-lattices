import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets1

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center1
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsLower7 : ℕ → Bool :=
  Strict.directTests .lower (RB.ofInt 7) (lowerB (RB.ofInt 7))
    lower7M minusJets lower7P plusJets 1

private theorem testsLower7_0 : allUpto testsLower7 2 := by decide +kernel
private theorem testsLower7_2 : slice testsLower7 2 2 := by decide +kernel
private theorem testsLower7_4 : slice testsLower7 4 2 := by decide +kernel
private theorem testsLower7_6 : slice testsLower7 6 2 := by decide +kernel
private theorem testsLower7_8 : slice testsLower7 8 2 := by decide +kernel
private theorem testsLower7_10 : slice testsLower7 10 2 := by decide +kernel
private theorem testsLower7_12 : slice testsLower7 12 2 := by decide +kernel
private theorem testsLower7_14 : slice testsLower7 14 2 := by decide +kernel
private theorem testsLower7_16 : slice testsLower7 16 2 := by decide +kernel
private theorem testsLower7_18 : slice testsLower7 18 2 := by decide +kernel
private theorem testsLower7_20 : slice testsLower7 20 2 := by decide +kernel
private theorem testsLower7_22 : slice testsLower7 22 2 := by decide +kernel
private theorem testsLower7_24 : slice testsLower7 24 2 := by decide +kernel
private theorem testsLower7_26 : slice testsLower7 26 2 := by decide +kernel
private theorem testsLower7_28 : slice testsLower7 28 2 := by decide +kernel
private theorem testsLower7_30 : slice testsLower7 30 2 := by decide +kernel
private theorem testsLower7_32 : slice testsLower7 32 2 := by decide +kernel
private theorem testsLower7_34 : slice testsLower7 34 2 := by decide +kernel
private theorem testsLower7_36 : slice testsLower7 36 2 := by decide +kernel
private theorem testsLower7_38 : slice testsLower7 38 2 := by decide +kernel
private theorem testsLower7_40 : slice testsLower7 40 2 := by decide +kernel
private theorem testsLower7_42 : slice testsLower7 42 2 := by decide +kernel
private theorem testsLower7_44 : slice testsLower7 44 2 := by decide +kernel
private theorem testsLower7_46 : slice testsLower7 46 2 := by decide +kernel
private theorem testsLower7_48 : slice testsLower7 48 2 := by decide +kernel
private theorem testsLower7_50 : slice testsLower7 50 2 := by decide +kernel
private theorem testsLower7_52 : slice testsLower7 52 2 := by decide +kernel
private theorem testsLower7_54 : slice testsLower7 54 2 := by decide +kernel
private theorem testsLower7_56 : slice testsLower7 56 2 := by decide +kernel
private theorem testsLower7_58 : slice testsLower7 58 2 := by decide +kernel
private theorem testsLower7_60 : slice testsLower7 60 2 := by decide +kernel
private theorem testsLower7_62 : slice testsLower7 62 2 := by decide +kernel
private theorem testsLower7_64 : slice testsLower7 64 2 := by decide +kernel
private theorem testsLower7_66 : slice testsLower7 66 2 := by decide +kernel
private theorem testsLower7_68 : slice testsLower7 68 2 := by decide +kernel
private theorem testsLower7_70 : slice testsLower7 70 2 := by decide +kernel
private theorem testsLower7_72 : slice testsLower7 72 2 := by decide +kernel
private theorem testsLower7_74 : slice testsLower7 74 2 := by decide +kernel
private theorem testsLower7_76 : slice testsLower7 76 2 := by decide +kernel
private theorem testsLower7_78 : slice testsLower7 78 1 := by decide +kernel

private theorem testsLower7_all : allUpto testsLower7 79 := by
  have h2 := appendSlice testsLower7_0 testsLower7_2
  have h4 := appendSlice h2 testsLower7_4
  have h6 := appendSlice h4 testsLower7_6
  have h8 := appendSlice h6 testsLower7_8
  have h10 := appendSlice h8 testsLower7_10
  have h12 := appendSlice h10 testsLower7_12
  have h14 := appendSlice h12 testsLower7_14
  have h16 := appendSlice h14 testsLower7_16
  have h18 := appendSlice h16 testsLower7_18
  have h20 := appendSlice h18 testsLower7_20
  have h22 := appendSlice h20 testsLower7_22
  have h24 := appendSlice h22 testsLower7_24
  have h26 := appendSlice h24 testsLower7_26
  have h28 := appendSlice h26 testsLower7_28
  have h30 := appendSlice h28 testsLower7_30
  have h32 := appendSlice h30 testsLower7_32
  have h34 := appendSlice h32 testsLower7_34
  have h36 := appendSlice h34 testsLower7_36
  have h38 := appendSlice h36 testsLower7_38
  have h40 := appendSlice h38 testsLower7_40
  have h42 := appendSlice h40 testsLower7_42
  have h44 := appendSlice h42 testsLower7_44
  have h46 := appendSlice h44 testsLower7_46
  have h48 := appendSlice h46 testsLower7_48
  have h50 := appendSlice h48 testsLower7_50
  have h52 := appendSlice h50 testsLower7_52
  have h54 := appendSlice h52 testsLower7_54
  have h56 := appendSlice h54 testsLower7_56
  have h58 := appendSlice h56 testsLower7_58
  have h60 := appendSlice h58 testsLower7_60
  have h62 := appendSlice h60 testsLower7_62
  have h64 := appendSlice h62 testsLower7_64
  have h66 := appendSlice h64 testsLower7_66
  have h68 := appendSlice h66 testsLower7_68
  have h70 := appendSlice h68 testsLower7_70
  have h72 := appendSlice h70 testsLower7_72
  have h74 := appendSlice h72 testsLower7_74
  have h76 := appendSlice h74 testsLower7_76
  have h78 := appendSlice h76 testsLower7_78
  exact h78

private def dualLower7 : ℕ → Bool :=
  Strict.dualTests .lower (RB.ofInt 7) (lowerB (RB.ofInt 7))
    lower7M minusJets lower7P plusJets 1

private theorem dualLower7_0 : allUpto dualLower7 20 := by decide +kernel
private theorem dualLower7_20 : slice dualLower7 20 20 := by decide +kernel
private theorem dualLower7_40 : slice dualLower7 40 20 := by decide +kernel
private theorem dualLower7_60 : slice dualLower7 60 19 := by decide +kernel

private theorem dualLower7_all : allUpto dualLower7 79 := by
  have h20 := appendSlice dualLower7_0 dualLower7_20
  have h40 := appendSlice h20 dualLower7_40
  have h60 := appendSlice h40 dualLower7_60
  exact h60

theorem lower7 : pair .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) false) (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) true) lower7M minusJets lower7P plusJets 1 := by
  exact Strict.checkPair testsLower7_all dualLower7_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center1
