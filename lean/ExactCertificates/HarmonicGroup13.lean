import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 52 to 55. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair52 : ∀ d, Matches (packets d 52) d 52 := by decide +kernel
theorem pair53 : ∀ d, Matches (packets d 53) d 53 := by decide +kernel
theorem pair54 : ∀ d, Matches (packets d 54) d 54 := by decide +kernel
theorem pair55 : ∀ d, Matches (packets d 55) d 55 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
