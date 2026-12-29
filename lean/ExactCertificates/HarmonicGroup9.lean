import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 36 to 39. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair36 : ∀ d, Matches (packets d 36) d 36 := by decide +kernel
theorem pair37 : ∀ d, Matches (packets d 37) d 37 := by decide +kernel
theorem pair38 : ∀ d, Matches (packets d 38) d 38 := by decide +kernel
theorem pair39 : ∀ d, Matches (packets d 39) d 39 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
