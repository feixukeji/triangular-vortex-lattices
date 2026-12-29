import ExactCertificates.TaylorGroup2Minus1
import ExactCertificates.TaylorGroup2Plus1
import ExactCertificates.TaylorGroup2Upper3
import ExactCertificates.TaylorGroup2Lower3
import ExactCertificates.TaylorGroup2Upper4
import ExactCertificates.TaylorGroup2Lower4
import ExactCertificates.TaylorGroup2Upper7
import ExactCertificates.TaylorGroup2Lower7

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
open Center2
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem signs2 : Signs 2 := by
  apply Tests.signs minusValid plusValid
  exact ⟨minus1, plus1, upper3, lower3, upper4, lower4, upper7, lower7,
    by decide +kernel, by decide +kernel⟩

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
