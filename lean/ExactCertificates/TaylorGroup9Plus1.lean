import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets9

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center9
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsPlus1 : ℕ → Bool :=
  Strict.tests (cancelFirst .plus) 9 (Shared.direct .plus
    (targetB .plus (RB.ofInt 1) (RB.ofInt 1))
    (result plus1M minusJets (ofTable (signedRows .plus plusBall plusBall false)) (-1) 9) 9)

private theorem testsPlus1_0 : allUpto testsPlus1 14 := by decide +kernel
private theorem testsPlus1_14 : slice testsPlus1 14 14 := by decide +kernel
private theorem testsPlus1_28 : slice testsPlus1 28 14 := by decide +kernel
private theorem testsPlus1_42 : slice testsPlus1 42 14 := by decide +kernel
private theorem testsPlus1_56 : slice testsPlus1 56 14 := by decide +kernel
private theorem testsPlus1_70 : slice testsPlus1 70 14 := by decide +kernel

private theorem testsPlus1_all : allUpto testsPlus1 84 := by
  have h14 := appendSlice testsPlus1_0 testsPlus1_14
  have h28 := appendSlice h14 testsPlus1_28
  have h42 := appendSlice h28 testsPlus1_42
  have h56 := appendSlice h42 testsPlus1_56
  have h70 := appendSlice h56 testsPlus1_70
  exact h70

theorem plus1 : scalar .plus (signedRows .plus plusBall plusBall false) plus1M minusJets 9 := by
  exact Strict.checkScalar testsPlus1_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center9
