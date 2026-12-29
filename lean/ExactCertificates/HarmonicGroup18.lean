import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 72 to 75. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair72 : ∀ d, Matches (packets d 72) d 72 := by decide +kernel
theorem pair73 : ∀ d, Matches (packets d 73) d 73 := by decide +kernel
theorem pair74 : ∀ d, Matches (packets d 74) d 74 := by decide +kernel
theorem pair75 : ∀ d, Matches (packets d 75) d 75 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
