import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 68 to 71. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair68 : ∀ d, Matches (packets d 68) d 68 := by decide +kernel
theorem pair69 : ∀ d, Matches (packets d 69) d 69 := by decide +kernel
theorem pair70 : ∀ d, Matches (packets d 70) d 70 := by decide +kernel
theorem pair71 : ∀ d, Matches (packets d 71) d 71 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
