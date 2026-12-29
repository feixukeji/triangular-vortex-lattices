import ExactCertificates.HarmonicValues

/-! Checked periodic products for the panels from 0 to 3. -/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem pair0 : ∀ d, Matches (packets d 0) d 0 := by decide +kernel
theorem pair1 : ∀ d, Matches (packets d 1) d 1 := by decide +kernel
theorem pair2 : ∀ d, Matches (packets d 2) d 2 := by decide +kernel
theorem pair3 : ∀ d, Matches (packets d 3) d 3 := by decide +kernel

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
