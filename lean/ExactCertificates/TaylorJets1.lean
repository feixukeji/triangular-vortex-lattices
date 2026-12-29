import ExactCertificates.TaylorSigns

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center1
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

def minusJets : Batch := read (jetFactor% false 1)
def plusJets : Batch := read (jetFactor% true 1)

theorem minusValid : ValidJets minusJets basis (-1) 1 := by decide +kernel
theorem plusValid : ValidJets plusJets basis 1 1 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center1
