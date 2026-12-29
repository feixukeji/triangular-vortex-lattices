import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 64 to 67. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair64 : ∀ d, Matches (packets d 64) d 64 := by decide +kernel
theorem pair65 : ∀ d, Matches (packets d 65) d 65 := by decide +kernel
theorem pair66 : ∀ d, Matches (packets d 66) d 66 := by decide +kernel
theorem pair67 : ∀ d, Matches (packets d 67) d 67 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
