import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 16 to 19. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair16 : ∀ d, Matches (packets d 16) d 16 := by decide +kernel
theorem pair17 : ∀ d, Matches (packets d 17) d 17 := by decide +kernel
theorem pair18 : ∀ d, Matches (packets d 18) d 18 := by decide +kernel
theorem pair19 : ∀ d, Matches (packets d 19) d 19 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
