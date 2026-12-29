import ExactCertificates.TaylorChunks
import ExactCertificates.TaylorJets3

/-! First ten upper-profile inequalities at center 3/4 for K = 7. -/

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center3
open SQC
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem firstGroup : allUpto (Strict.directTests .upper (RB.ofInt 7) (upperB (RB.ofInt 7))
    upper7M minusJets upper7P plusJets 3) 10 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Center3
