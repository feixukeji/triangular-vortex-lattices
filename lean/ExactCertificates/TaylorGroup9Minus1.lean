import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets9

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center9
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
open Vortex.Repulsive.Rows.Packing (slice appendSlice)
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def testsMinus1 : ℕ → Bool :=
  Strict.tests (cancelFirst .minus) 9 (Shared.direct .minus
    (targetB .minus (RB.ofInt 1) (RB.ofInt 1))
    (result minus1M minusJets (ofTable (signedRows .minus plusBall plusBall false)) (-1) 9) 9)

private theorem testsMinus1_0 : allUpto testsMinus1 14 := by decide +kernel
private theorem testsMinus1_14 : slice testsMinus1 14 14 := by decide +kernel
private theorem testsMinus1_28 : slice testsMinus1 28 14 := by decide +kernel
private theorem testsMinus1_42 : slice testsMinus1 42 14 := by decide +kernel
private theorem testsMinus1_56 : slice testsMinus1 56 14 := by decide +kernel
private theorem testsMinus1_70 : slice testsMinus1 70 13 := by decide +kernel

private theorem testsMinus1_all : allUpto testsMinus1 83 := by
  have h14 := appendSlice testsMinus1_0 testsMinus1_14
  have h28 := appendSlice h14 testsMinus1_28
  have h42 := appendSlice h28 testsMinus1_42
  have h56 := appendSlice h42 testsMinus1_56
  have h70 := appendSlice h56 testsMinus1_70
  exact h70

theorem minus1 : scalar .minus (signedRows .minus plusBall plusBall false) minus1M minusJets 9 := by
  exact Strict.checkScalar testsMinus1_all

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center9
