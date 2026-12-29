import ExactCertificates.HarmonicGroup0
import ExactCertificates.HarmonicGroup1
import ExactCertificates.HarmonicGroup2
import ExactCertificates.HarmonicGroup3
import ExactCertificates.HarmonicGroup4
import ExactCertificates.HarmonicGroup5
import ExactCertificates.HarmonicGroup6
import ExactCertificates.HarmonicGroup7
import ExactCertificates.HarmonicGroup8
import ExactCertificates.HarmonicGroup9
import ExactCertificates.HarmonicGroup10
import ExactCertificates.HarmonicGroup11
import ExactCertificates.HarmonicGroup12
import ExactCertificates.HarmonicGroup13
import ExactCertificates.HarmonicGroup14
import ExactCertificates.HarmonicGroup15
import ExactCertificates.HarmonicGroup16
import ExactCertificates.HarmonicGroup17
import ExactCertificates.HarmonicGroup18

/-! Identification of the stored periodic Fourier products with the proven model. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics

theorem matched (d : Bool) (i : Panel) : Matches (packets d i) d i := by
  fin_cases i
  · exact pair0 d
  · exact pair1 d
  · exact pair2 d
  · exact pair3 d
  · exact pair4 d
  · exact pair5 d
  · exact pair6 d
  · exact pair7 d
  · exact pair8 d
  · exact pair9 d
  · exact pair10 d
  · exact pair11 d
  · exact pair12 d
  · exact pair13 d
  · exact pair14 d
  · exact pair15 d
  · exact pair16 d
  · exact pair17 d
  · exact pair18 d
  · exact pair19 d
  · exact pair20 d
  · exact pair21 d
  · exact pair22 d
  · exact pair23 d
  · exact pair24 d
  · exact pair25 d
  · exact pair26 d
  · exact pair27 d
  · exact pair28 d
  · exact pair29 d
  · exact pair30 d
  · exact pair31 d
  · exact pair32 d
  · exact pair33 d
  · exact pair34 d
  · exact pair35 d
  · exact pair36 d
  · exact pair37 d
  · exact pair38 d
  · exact pair39 d
  · exact pair40 d
  · exact pair41 d
  · exact pair42 d
  · exact pair43 d
  · exact pair44 d
  · exact pair45 d
  · exact pair46 d
  · exact pair47 d
  · exact pair48 d
  · exact pair49 d
  · exact pair50 d
  · exact pair51 d
  · exact pair52 d
  · exact pair53 d
  · exact pair54 d
  · exact pair55 d
  · exact pair56 d
  · exact pair57 d
  · exact pair58 d
  · exact pair59 d
  · exact pair60 d
  · exact pair61 d
  · exact pair62 d
  · exact pair63 d
  · exact pair64 d
  · exact pair65 d
  · exact pair66 d
  · exact pair67 d
  · exact pair68 d
  · exact pair69 d
  · exact pair70 d
  · exact pair71 d
  · exact pair72 d
  · exact pair73 d
  · exact pair74 d
  · exact pair75 d

theorem fastBoxes_eq : fastBoxes = boxes := fromPackets_eq matched

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
