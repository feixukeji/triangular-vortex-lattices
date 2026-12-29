import ExactCertificates.SampleEntry
import ExactCertificates.SampleData

/-! All 1080 entries, for both signs, at the proposed aggregate. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

private theorem checked0 : sampleCheck candidateTotal 0 := by decide +kernel
private theorem checked1 : sampleCheck candidateTotal 1 := by decide +kernel
private theorem checked2 : sampleCheck candidateTotal 2 := by decide +kernel
private theorem checked3 : sampleCheck candidateTotal 3 := by decide +kernel
private theorem checked4 : sampleCheck candidateTotal 4 := by decide +kernel
private theorem checked5 : sampleCheck candidateTotal 5 := by decide +kernel
private theorem checked6 : sampleCheck candidateTotal 6 := by decide +kernel
private theorem checked7 : sampleCheck candidateTotal 7 := by decide +kernel
private theorem checked8 : sampleCheck candidateTotal 8 := by decide +kernel
private theorem checked9 : sampleCheck candidateTotal 9 := by decide +kernel

theorem sample_checks (k : Fin 10) : sampleCheck candidateTotal k.val := by
  fin_cases k
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9

end TriangularVortexLattices.ExactCertificates.Bounds
