import ExactCertificates.TaylorGroup3Minus1
import ExactCertificates.TaylorGroup3Plus1
import ExactCertificates.TaylorGroup3Upper3
import ExactCertificates.TaylorGroup3Lower3
import ExactCertificates.TaylorGroup3Upper4
import ExactCertificates.TaylorGroup3Lower4
import ExactCertificates.TaylorGroup3Upper7
import ExactCertificates.TaylorGroup3Lower7

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
open Center3
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem signs3 : Signs 3 := by
  apply Tests.signs minusValid plusValid
  exact ⟨minus1, plus1, upper3, lower3, upper4, lower4, upper7, lower7,
    by decide +kernel, by decide +kernel⟩

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
