import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 44 to 47. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair44 : ∀ d, Matches (packets d 44) d 44 := by decide +kernel
theorem pair45 : ∀ d, Matches (packets d 45) d 45 := by decide +kernel
theorem pair46 : ∀ d, Matches (packets d 46) d 46 := by decide +kernel
theorem pair47 : ∀ d, Matches (packets d 47) d 47 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
