import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 48 to 51. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair48 : ∀ d, Matches (packets d 48) d 48 := by decide +kernel
theorem pair49 : ∀ d, Matches (packets d 49) d 49 := by decide +kernel
theorem pair50 : ∀ d, Matches (packets d 50) d 50 := by decide +kernel
theorem pair51 : ∀ d, Matches (packets d 51) d 51 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
