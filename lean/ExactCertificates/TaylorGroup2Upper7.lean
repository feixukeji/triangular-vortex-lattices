import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets2

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center2
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsUpper7 : ℕ → Bool :=
  Strict.directTests .upper (RB.ofInt 7) (upperB (RB.ofInt 7))
    upper7M minusJets upper7P plusJets 2

private theorem testsUpper7_0 : allUpto testsUpper7 1 := by decide +kernel
private theorem testsUpper7_1 : slice testsUpper7 1 1 := by decide +kernel
private theorem testsUpper7_2 : slice testsUpper7 2 1 := by decide +kernel
private theorem testsUpper7_3 : slice testsUpper7 3 1 := by decide +kernel
private theorem testsUpper7_4 : slice testsUpper7 4 1 := by decide +kernel
private theorem testsUpper7_5 : slice testsUpper7 5 1 := by decide +kernel
private theorem testsUpper7_6 : slice testsUpper7 6 1 := by decide +kernel
private theorem testsUpper7_7 : slice testsUpper7 7 1 := by decide +kernel
private theorem testsUpper7_8 : slice testsUpper7 8 1 := by decide +kernel
private theorem testsUpper7_9 : slice testsUpper7 9 1 := by decide +kernel
private theorem testsUpper7_10 : slice testsUpper7 10 1 := by decide +kernel
private theorem testsUpper7_11 : slice testsUpper7 11 1 := by decide +kernel
private theorem testsUpper7_12 : slice testsUpper7 12 1 := by decide +kernel
private theorem testsUpper7_13 : slice testsUpper7 13 1 := by decide +kernel
private theorem testsUpper7_14 : slice testsUpper7 14 1 := by decide +kernel
private theorem testsUpper7_15 : slice testsUpper7 15 1 := by decide +kernel
private theorem testsUpper7_16 : slice testsUpper7 16 1 := by decide +kernel
private theorem testsUpper7_17 : slice testsUpper7 17 1 := by decide +kernel
private theorem testsUpper7_18 : slice testsUpper7 18 1 := by decide +kernel
private theorem testsUpper7_19 : slice testsUpper7 19 1 := by decide +kernel
private theorem testsUpper7_20 : slice testsUpper7 20 1 := by decide +kernel
private theorem testsUpper7_21 : slice testsUpper7 21 1 := by decide +kernel
private theorem testsUpper7_22 : slice testsUpper7 22 1 := by decide +kernel
private theorem testsUpper7_23 : slice testsUpper7 23 1 := by decide +kernel
private theorem testsUpper7_24 : slice testsUpper7 24 1 := by decide +kernel
private theorem testsUpper7_25 : slice testsUpper7 25 1 := by decide +kernel
private theorem testsUpper7_26 : slice testsUpper7 26 1 := by decide +kernel
private theorem testsUpper7_27 : slice testsUpper7 27 1 := by decide +kernel
private theorem testsUpper7_28 : slice testsUpper7 28 1 := by decide +kernel
private theorem testsUpper7_29 : slice testsUpper7 29 1 := by decide +kernel
private theorem testsUpper7_30 : slice testsUpper7 30 1 := by decide +kernel
private theorem testsUpper7_31 : slice testsUpper7 31 1 := by decide +kernel
private theorem testsUpper7_32 : slice testsUpper7 32 1 := by decide +kernel
private theorem testsUpper7_33 : slice testsUpper7 33 1 := by decide +kernel
private theorem testsUpper7_34 : slice testsUpper7 34 1 := by decide +kernel
private theorem testsUpper7_35 : slice testsUpper7 35 1 := by decide +kernel
private theorem testsUpper7_36 : slice testsUpper7 36 1 := by decide +kernel
private theorem testsUpper7_37 : slice testsUpper7 37 1 := by decide +kernel
private theorem testsUpper7_38 : slice testsUpper7 38 1 := by decide +kernel
private theorem testsUpper7_39 : slice testsUpper7 39 1 := by decide +kernel
private theorem testsUpper7_40 : slice testsUpper7 40 1 := by decide +kernel
private theorem testsUpper7_41 : slice testsUpper7 41 1 := by decide +kernel
private theorem testsUpper7_42 : slice testsUpper7 42 1 := by decide +kernel
private theorem testsUpper7_43 : slice testsUpper7 43 1 := by decide +kernel
private theorem testsUpper7_44 : slice testsUpper7 44 1 := by decide +kernel
private theorem testsUpper7_45 : slice testsUpper7 45 1 := by decide +kernel
private theorem testsUpper7_46 : slice testsUpper7 46 1 := by decide +kernel
private theorem testsUpper7_47 : slice testsUpper7 47 1 := by decide +kernel
private theorem testsUpper7_48 : slice testsUpper7 48 1 := by decide +kernel
private theorem testsUpper7_49 : slice testsUpper7 49 1 := by decide +kernel
private theorem testsUpper7_50 : slice testsUpper7 50 1 := by decide +kernel
private theorem testsUpper7_51 : slice testsUpper7 51 1 := by decide +kernel
private theorem testsUpper7_52 : slice testsUpper7 52 1 := by decide +kernel
private theorem testsUpper7_53 : slice testsUpper7 53 1 := by decide +kernel
private theorem testsUpper7_54 : slice testsUpper7 54 1 := by decide +kernel
private theorem testsUpper7_55 : slice testsUpper7 55 1 := by decide +kernel
private theorem testsUpper7_56 : slice testsUpper7 56 1 := by decide +kernel
private theorem testsUpper7_57 : slice testsUpper7 57 1 := by decide +kernel
private theorem testsUpper7_58 : slice testsUpper7 58 1 := by decide +kernel
private theorem testsUpper7_59 : slice testsUpper7 59 1 := by decide +kernel
private theorem testsUpper7_60 : slice testsUpper7 60 1 := by decide +kernel
private theorem testsUpper7_61 : slice testsUpper7 61 1 := by decide +kernel
private theorem testsUpper7_62 : slice testsUpper7 62 1 := by decide +kernel
private theorem testsUpper7_63 : slice testsUpper7 63 1 := by decide +kernel
private theorem testsUpper7_64 : slice testsUpper7 64 1 := by decide +kernel
private theorem testsUpper7_65 : slice testsUpper7 65 1 := by decide +kernel
private theorem testsUpper7_66 : slice testsUpper7 66 1 := by decide +kernel
private theorem testsUpper7_67 : slice testsUpper7 67 1 := by decide +kernel
private theorem testsUpper7_68 : slice testsUpper7 68 1 := by decide +kernel
private theorem testsUpper7_69 : slice testsUpper7 69 1 := by decide +kernel
private theorem testsUpper7_70 : slice testsUpper7 70 1 := by decide +kernel
private theorem testsUpper7_71 : slice testsUpper7 71 1 := by decide +kernel
private theorem testsUpper7_72 : slice testsUpper7 72 1 := by decide +kernel
private theorem testsUpper7_73 : slice testsUpper7 73 1 := by decide +kernel
private theorem testsUpper7_74 : slice testsUpper7 74 1 := by decide +kernel
private theorem testsUpper7_75 : slice testsUpper7 75 1 := by decide +kernel
private theorem testsUpper7_76 : slice testsUpper7 76 1 := by decide +kernel
private theorem testsUpper7_77 : slice testsUpper7 77 1 := by decide +kernel
private theorem testsUpper7_78 : slice testsUpper7 78 1 := by decide +kernel

private theorem testsUpper7_all : allUpto testsUpper7 79 := by
  have h1 := appendSlice testsUpper7_0 testsUpper7_1
  have h2 := appendSlice h1 testsUpper7_2
  have h3 := appendSlice h2 testsUpper7_3
  have h4 := appendSlice h3 testsUpper7_4
  have h5 := appendSlice h4 testsUpper7_5
  have h6 := appendSlice h5 testsUpper7_6
  have h7 := appendSlice h6 testsUpper7_7
  have h8 := appendSlice h7 testsUpper7_8
  have h9 := appendSlice h8 testsUpper7_9
  have h10 := appendSlice h9 testsUpper7_10
  have h11 := appendSlice h10 testsUpper7_11
  have h12 := appendSlice h11 testsUpper7_12
  have h13 := appendSlice h12 testsUpper7_13
  have h14 := appendSlice h13 testsUpper7_14
  have h15 := appendSlice h14 testsUpper7_15
  have h16 := appendSlice h15 testsUpper7_16
  have h17 := appendSlice h16 testsUpper7_17
  have h18 := appendSlice h17 testsUpper7_18
  have h19 := appendSlice h18 testsUpper7_19
  have h20 := appendSlice h19 testsUpper7_20
  have h21 := appendSlice h20 testsUpper7_21
  have h22 := appendSlice h21 testsUpper7_22
  have h23 := appendSlice h22 testsUpper7_23
  have h24 := appendSlice h23 testsUpper7_24
  have h25 := appendSlice h24 testsUpper7_25
  have h26 := appendSlice h25 testsUpper7_26
  have h27 := appendSlice h26 testsUpper7_27
  have h28 := appendSlice h27 testsUpper7_28
  have h29 := appendSlice h28 testsUpper7_29
  have h30 := appendSlice h29 testsUpper7_30
  have h31 := appendSlice h30 testsUpper7_31
  have h32 := appendSlice h31 testsUpper7_32
  have h33 := appendSlice h32 testsUpper7_33
  have h34 := appendSlice h33 testsUpper7_34
  have h35 := appendSlice h34 testsUpper7_35
  have h36 := appendSlice h35 testsUpper7_36
  have h37 := appendSlice h36 testsUpper7_37
  have h38 := appendSlice h37 testsUpper7_38
  have h39 := appendSlice h38 testsUpper7_39
  have h40 := appendSlice h39 testsUpper7_40
  have h41 := appendSlice h40 testsUpper7_41
  have h42 := appendSlice h41 testsUpper7_42
  have h43 := appendSlice h42 testsUpper7_43
  have h44 := appendSlice h43 testsUpper7_44
  have h45 := appendSlice h44 testsUpper7_45
  have h46 := appendSlice h45 testsUpper7_46
  have h47 := appendSlice h46 testsUpper7_47
  have h48 := appendSlice h47 testsUpper7_48
  have h49 := appendSlice h48 testsUpper7_49
  have h50 := appendSlice h49 testsUpper7_50
  have h51 := appendSlice h50 testsUpper7_51
  have h52 := appendSlice h51 testsUpper7_52
  have h53 := appendSlice h52 testsUpper7_53
  have h54 := appendSlice h53 testsUpper7_54
  have h55 := appendSlice h54 testsUpper7_55
  have h56 := appendSlice h55 testsUpper7_56
  have h57 := appendSlice h56 testsUpper7_57
  have h58 := appendSlice h57 testsUpper7_58
  have h59 := appendSlice h58 testsUpper7_59
  have h60 := appendSlice h59 testsUpper7_60
  have h61 := appendSlice h60 testsUpper7_61
  have h62 := appendSlice h61 testsUpper7_62
  have h63 := appendSlice h62 testsUpper7_63
  have h64 := appendSlice h63 testsUpper7_64
  have h65 := appendSlice h64 testsUpper7_65
  have h66 := appendSlice h65 testsUpper7_66
  have h67 := appendSlice h66 testsUpper7_67
  have h68 := appendSlice h67 testsUpper7_68
  have h69 := appendSlice h68 testsUpper7_69
  have h70 := appendSlice h69 testsUpper7_70
  have h71 := appendSlice h70 testsUpper7_71
  have h72 := appendSlice h71 testsUpper7_72
  have h73 := appendSlice h72 testsUpper7_73
  have h74 := appendSlice h73 testsUpper7_74
  have h75 := appendSlice h74 testsUpper7_75
  have h76 := appendSlice h75 testsUpper7_76
  have h77 := appendSlice h76 testsUpper7_77
  have h78 := appendSlice h77 testsUpper7_78
  exact h78

private def dualUpper7 : ℕ → Bool :=
  Strict.dualTests .upper (RB.ofInt 7) (upperB (RB.ofInt 7))
    upper7M minusJets upper7P plusJets 2

private theorem dualUpper7_0 : allUpto dualUpper7 20 := by decide +kernel
private theorem dualUpper7_20 : slice dualUpper7 20 20 := by decide +kernel
private theorem dualUpper7_40 : slice dualUpper7 40 20 := by decide +kernel
private theorem dualUpper7_60 : slice dualUpper7 60 19 := by decide +kernel

private theorem dualUpper7_all : allUpto dualUpper7 79 := by
  have h20 := appendSlice dualUpper7_0 dualUpper7_20
  have h40 := appendSlice h20 dualUpper7_40
  have h60 := appendSlice h40 dualUpper7_60
  exact h60

theorem upper7 : pair .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) false) (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) true) upper7M minusJets upper7P plusJets 2 := by
  exact Strict.checkPair testsUpper7_all dualUpper7_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center2
