import ExactCertificates.TaylorGroup8Minus1
import ExactCertificates.TaylorGroup8Plus1
import ExactCertificates.TaylorGroup8Upper3
import ExactCertificates.TaylorGroup8Lower3
import ExactCertificates.TaylorGroup8Upper4
import ExactCertificates.TaylorGroup8Lower4
import ExactCertificates.TaylorGroup8Upper7
import ExactCertificates.TaylorGroup8Lower7

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
open Center8
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem signs8 : Signs 8 := by
  apply Tests.signs minusValid plusValid
  exact ⟨minus1, plus1, upper3, lower3, upper4, lower4, upper7, lower7,
    by decide +kernel, by decide +kernel⟩

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
