import ExactCertificates.TaylorGroup0Minus1
import ExactCertificates.TaylorGroup0Plus1
import ExactCertificates.TaylorGroup0Upper3
import ExactCertificates.TaylorGroup0Lower3
import ExactCertificates.TaylorGroup0Upper4
import ExactCertificates.TaylorGroup0Lower4
import ExactCertificates.TaylorGroup0Upper7
import ExactCertificates.TaylorGroup0Lower7

namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
open Center0
set_option maxRecDepth 32000
set_option maxHeartbeats 48000000
set_option Elab.async false

theorem signs0 : Signs 0 := by
  apply Tests.signs minusValid plusValid
  exact ⟨minus1, plus1, upper3, lower3, upper4, lower4, upper7, lower7,
    by decide +kernel, by decide +kernel⟩

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets
