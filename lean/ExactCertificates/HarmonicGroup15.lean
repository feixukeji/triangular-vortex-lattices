import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 60 to 63. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair60 : ∀ d, Matches (packets d 60) d 60 := by decide +kernel
theorem pair61 : ∀ d, Matches (packets d 61) d 61 := by decide +kernel
theorem pair62 : ∀ d, Matches (packets d 62) d 62 := by decide +kernel
theorem pair63 : ∀ d, Matches (packets d 63) d 63 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
