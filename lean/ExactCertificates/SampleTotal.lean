import ExactCertificates.SampleStart
import ExactCertificates.SamplePanel1
import ExactCertificates.SamplePanel2
import ExactCertificates.SamplePanel3
import ExactCertificates.SamplePanel4
import ExactCertificates.SamplePanel5
import ExactCertificates.SamplePanel6
import ExactCertificates.SamplePanel7
import ExactCertificates.SamplePanel8
import ExactCertificates.SamplePanel9
import ExactCertificates.SamplePanel10
import ExactCertificates.SamplePanel11
import ExactCertificates.SamplePanel12
import ExactCertificates.SamplePanel13
import ExactCertificates.SamplePanel14
import ExactCertificates.SamplePanel15
import ExactCertificates.SamplePanel16
import ExactCertificates.SamplePanel17
import ExactCertificates.SamplePanel18
import ExactCertificates.SamplePanel19
import ExactCertificates.SamplePanel20
import ExactCertificates.SamplePanel21
import ExactCertificates.SamplePanel22
import ExactCertificates.SamplePanel23
import ExactCertificates.SamplePanel24
import ExactCertificates.SamplePanel25
import ExactCertificates.SamplePanel26
import ExactCertificates.SamplePanel27
import ExactCertificates.SamplePanel28
import ExactCertificates.SamplePanel29

/-! The aggregate for all thirty panels, retaining both integer dot products. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
set_option maxRecDepth 3000

def totalPair : ℤ × ℤ :=
  pair0 + pair1 + pair2 + pair3 + pair4 + pair5 + pair6 + pair7 + pair8 + pair9 + pair10 + pair11 + pair12 + pair13 + pair14 + pair15 + pair16 + pair17 + pair18 + pair19 + pair20 + pair21 + pair22 + pair23 + pair24 + pair25 + pair26 + pair27 + pair28 + pair29
theorem totalValid : Valid 0 1680 totalPair :=
  (((((((((((((((((((((((((((((panel0.join panel1).join panel2).join panel3).join panel4).join panel5).join panel6).join panel7).join panel8).join panel9).join panel10).join panel11).join panel12).join panel13).join panel14).join panel15).join panel16).join panel17).join panel18).join panel19).join panel20).join panel21).join panel22).join panel23).join panel24).join panel25).join panel26).join panel27).join panel28).join panel29)

end TriangularVortexLattices.ExactCertificates.Bounds
