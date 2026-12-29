import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 4 to 7. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair4 : ∀ d, Matches (packets d 4) d 4 := by decide +kernel
theorem pair5 : ∀ d, Matches (packets d 5) d 5 := by decide +kernel
theorem pair6 : ∀ d, Matches (packets d 6) d 6 := by decide +kernel
theorem pair7 : ∀ d, Matches (packets d 7) d 7 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
