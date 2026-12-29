import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 40 to 43. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair40 : ∀ d, Matches (packets d 40) d 40 := by decide +kernel
theorem pair41 : ∀ d, Matches (packets d 41) d 41 := by decide +kernel
theorem pair42 : ∀ d, Matches (packets d 42) d 42 := by decide +kernel
theorem pair43 : ∀ d, Matches (packets d 43) d 43 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
