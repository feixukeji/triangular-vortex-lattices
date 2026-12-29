import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 24 to 27. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair24 : ∀ d, Matches (packets d 24) d 24 := by decide +kernel
theorem pair25 : ∀ d, Matches (packets d 25) d 25 := by decide +kernel
theorem pair26 : ∀ d, Matches (packets d 26) d 26 := by decide +kernel
theorem pair27 : ∀ d, Matches (packets d 27) d 27 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
