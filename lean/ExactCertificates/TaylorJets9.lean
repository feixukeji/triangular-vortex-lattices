import ExactCertificates.TaylorSigns

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center9
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

def minusJets : Batch := read (jetFactor% false 9)
def plusJets : Batch := read (jetFactor% true 9)

theorem minusValid : ValidJets minusJets basis (-1) 9 := by decide +kernel
theorem plusValid : ValidJets plusJets basis 1 9 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center9
