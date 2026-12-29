import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 20 to 23. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair20 : ∀ d, Matches (packets d 20) d 20 := by decide +kernel
theorem pair21 : ∀ d, Matches (packets d 21) d 21 := by decide +kernel
theorem pair22 : ∀ d, Matches (packets d 22) d 22 := by decide +kernel
theorem pair23 : ∀ d, Matches (packets d 23) d 23 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
