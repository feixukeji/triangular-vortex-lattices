import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 8 to 11. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair8 : ∀ d, Matches (packets d 8) d 8 := by decide +kernel
theorem pair9 : ∀ d, Matches (packets d 9) d 9 := by decide +kernel
theorem pair10 : ∀ d, Matches (packets d 10) d 10 := by decide +kernel
theorem pair11 : ∀ d, Matches (packets d 11) d 11 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
