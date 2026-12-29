import ExactCertificates.TaylorChunks

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def minusJets : Batch := read (jetFactor% false 19)
private def plusJets : Batch := read (jetFactor% true 19)

private theorem minusValid : ValidJets minusJets basis (-1) 19 := by decide +kernel
private theorem plusValid : ValidJets plusJets basis 1 19 := by decide +kernel

private theorem minus1 : scalar .minus (signedRows .minus plusBall plusBall false) minus1M minusJets 19 := by
  apply Strict.checkScalar
  apply Vortex.Repulsive.Rows.Packing.appendSlice (start := 79) (length := 4)
  · apply Strict.groups <;> decide +kernel
  · decide +kernel

private theorem plus1 : scalar .plus (signedRows .plus plusBall plusBall false) plus1M minusJets 19 := by
  apply Strict.checkScalar
  apply Vortex.Repulsive.Rows.Packing.appendSlice (start := 79) (length := 5)
  · apply Strict.groups <;> decide +kernel
  · decide +kernel

private theorem upper3 : pair .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) false) (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) true) upper3M minusJets upper3P plusJets 19 := by
  apply Strict.checkPair <;> apply Strict.groups <;> decide +kernel

private theorem lower3 : pair .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) (signedRows .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) false) (signedRows .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) true) lower3M minusJets lower3P plusJets 19 := by
  apply Strict.checkPair <;> apply Strict.groups <;> decide +kernel

private theorem upper4 : pair .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) false) (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) true) upper4M minusJets upper4P plusJets 19 := by
  apply Strict.checkPair <;> apply Strict.groups <;> decide +kernel

private theorem lower4 : pair .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) false) (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) true) lower4M minusJets lower4P plusJets 19 := by
  apply Strict.checkPair <;> apply Strict.groups <;> decide +kernel

private theorem upper7 : pair .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) false) (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) true) upper7M minusJets upper7P plusJets 19 := by
  apply Strict.checkPair <;> apply Strict.groups <;> decide +kernel

private theorem lower7 : pair .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) false) (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) true) lower7M minusJets lower7P plusJets 19 := by
  apply Strict.checkPair <;> apply Strict.groups <;> decide +kernel

theorem signs19 : Signs 19 := by
  apply Tests.signs minusValid plusValid
  exact ⟨minus1, plus1, upper3, lower3, upper4, lower4, upper7, lower7,
    by decide +kernel, by decide +kernel⟩

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
