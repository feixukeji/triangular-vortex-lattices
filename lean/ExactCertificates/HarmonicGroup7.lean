import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 28 to 31. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair28 : ∀ d, Matches (packets d 28) d 28 := by decide +kernel
theorem pair29 : ∀ d, Matches (packets d 29) d 29 := by decide +kernel
theorem pair30 : ∀ d, Matches (packets d 30) d 30 := by decide +kernel
theorem pair31 : ∀ d, Matches (packets d 31) d 31 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
