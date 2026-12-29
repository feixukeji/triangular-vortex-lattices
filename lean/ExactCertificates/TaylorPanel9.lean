import ExactCertificates.TaylorGroup9Minus1
import ExactCertificates.TaylorGroup9Plus1
import ExactCertificates.TaylorGroup9Upper3
import ExactCertificates.TaylorGroup9Lower3
import ExactCertificates.TaylorGroup9Upper4
import ExactCertificates.TaylorGroup9Lower4
import ExactCertificates.TaylorGroup9Upper7
import ExactCertificates.TaylorGroup9Lower7

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
open Center9
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem signs9 : Signs 9 := by
  apply Tests.signs minusValid plusValid
  exact ⟨minus1, plus1, upper3, lower3, upper4, lower4, upper7, lower7,
    by decide +kernel, by decide +kernel⟩

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
