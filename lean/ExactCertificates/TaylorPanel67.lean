import ExactCertificates.TaylorSigns

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

private def minusJets : Batch := read (jetFactor% false 67)
private def plusJets : Batch := read (jetFactor% true 67)

private theorem minusValid : ValidJets minusJets basis (-1) 67 := by decide +kernel
private theorem plusValid : ValidJets plusJets basis 1 67 := by decide +kernel

theorem signs67 : Signs 67 := by
  apply Tests.signs minusValid plusValid
  constructor <;> decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
