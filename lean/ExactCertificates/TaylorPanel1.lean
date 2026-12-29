import ExactCertificates.TaylorGroup1Minus1
import ExactCertificates.TaylorGroup1Plus1
import ExactCertificates.TaylorGroup1Upper3
import ExactCertificates.TaylorGroup1Lower3
import ExactCertificates.TaylorGroup1Upper4
import ExactCertificates.TaylorGroup1Lower4
import ExactCertificates.TaylorGroup1Upper7
import ExactCertificates.TaylorGroup1Lower7

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
open Center1
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem signs1 : Signs 1 := by
  apply Tests.signs minusValid plusValid
  exact ⟨minus1, plus1, upper3, lower3, upper4, lower4, upper7, lower7,
    by decide +kernel, by decide +kernel⟩

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
