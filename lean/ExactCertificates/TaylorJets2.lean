import ExactCertificates.TaylorSigns

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center2
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

def minusJets : Batch := read (jetFactor% false 2)
def plusJets : Batch := read (jetFactor% true 2)

theorem minusValid : ValidJets minusJets basis (-1) 2 := by decide +kernel
theorem plusValid : ValidJets plusJets basis 1 2 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center2
