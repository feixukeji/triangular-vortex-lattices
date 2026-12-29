import ExactCertificates.TaylorSigns

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def minusJets : Batch := read (jetFactor% false 55)
private def plusJets : Batch := read (jetFactor% true 55)

private theorem minusValid : ValidJets minusJets basis (-1) 55 := by decide +kernel
private theorem plusValid : ValidJets plusJets basis 1 55 := by decide +kernel

theorem signs55 : Signs 55 := by
  apply Tests.signs minusValid plusValid
  constructor <;> decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
