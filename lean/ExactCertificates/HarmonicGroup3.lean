import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 12 to 15. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair12 : ∀ d, Matches (packets d 12) d 12 := by decide +kernel
theorem pair13 : ∀ d, Matches (packets d 13) d 13 := by decide +kernel
theorem pair14 : ∀ d, Matches (packets d 14) d 14 := by decide +kernel
theorem pair15 : ∀ d, Matches (packets d 15) d 15 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
