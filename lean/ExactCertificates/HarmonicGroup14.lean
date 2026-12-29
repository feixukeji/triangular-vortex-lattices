import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 56 to 59. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair56 : ∀ d, Matches (packets d 56) d 56 := by decide +kernel
theorem pair57 : ∀ d, Matches (packets d 57) d 57 := by decide +kernel
theorem pair58 : ∀ d, Matches (packets d 58) d 58 := by decide +kernel
theorem pair59 : ∀ d, Matches (packets d 59) d 59 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
