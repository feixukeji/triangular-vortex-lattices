import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 32 to 35. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair32 : ∀ d, Matches (packets d 32) d 32 := by decide +kernel
theorem pair33 : ∀ d, Matches (packets d 33) d 33 := by decide +kernel
theorem pair34 : ∀ d, Matches (packets d 34) d 34 := by decide +kernel
theorem pair35 : ∀ d, Matches (packets d 35) d 35 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
