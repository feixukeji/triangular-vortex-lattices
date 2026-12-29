import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 18. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1008 : SeedData := computeSeed% 1008 4
private theorem seedStep1008_valid : SeedValid 1008 4 seedStep1008 := by decide +kernel
private def seedStep1012 : SeedData := computeSeed% 1012 4
private theorem seedStep1012_valid : SeedValid 1012 4 seedStep1012 := by decide +kernel
private def seedStep1016 : SeedData := computeSeed% 1016 4
private theorem seedStep1016_valid : SeedValid 1016 4 seedStep1016 := by decide +kernel
private def seedStep1020 : SeedData := computeSeed% 1020 4
private theorem seedStep1020_valid : SeedValid 1020 4 seedStep1020 := by decide +kernel
private def seedStep1024 : SeedData := computeSeed% 1024 4
private theorem seedStep1024_valid : SeedValid 1024 4 seedStep1024 := by decide +kernel
private def seedStep1028 : SeedData := computeSeed% 1028 4
private theorem seedStep1028_valid : SeedValid 1028 4 seedStep1028 := by decide +kernel
private def seedStep1032 : SeedData := computeSeed% 1032 4
private theorem seedStep1032_valid : SeedValid 1032 4 seedStep1032 := by decide +kernel
private def seedStep1036 : SeedData := computeSeed% 1036 4
private theorem seedStep1036_valid : SeedValid 1036 4 seedStep1036 := by decide +kernel
private def seedStep1040 : SeedData := computeSeed% 1040 4
private theorem seedStep1040_valid : SeedValid 1040 4 seedStep1040 := by decide +kernel
private def seedStep1044 : SeedData := computeSeed% 1044 4
private theorem seedStep1044_valid : SeedValid 1044 4 seedStep1044 := by decide +kernel
private def seedStep1048 : SeedData := computeSeed% 1048 4
private theorem seedStep1048_valid : SeedValid 1048 4 seedStep1048 := by decide +kernel
private def seedStep1052 : SeedData := computeSeed% 1052 4
private theorem seedStep1052_valid : SeedValid 1052 4 seedStep1052 := by decide +kernel
private def seedStep1056 : SeedData := computeSeed% 1056 4
private theorem seedStep1056_valid : SeedValid 1056 4 seedStep1056 := by decide +kernel
private def seedStep1060 : SeedData := computeSeed% 1060 4
private theorem seedStep1060_valid : SeedValid 1060 4 seedStep1060 := by decide +kernel

def seedPair18 : SeedData :=
  seedStep1008 +
  seedStep1012 +
  seedStep1016 +
  seedStep1020 +
  seedStep1024 +
  seedStep1028 +
  seedStep1032 +
  seedStep1036 +
  seedStep1040 +
  seedStep1044 +
  seedStep1048 +
  seedStep1052 +
  seedStep1056 +
  seedStep1060

theorem seedPanel18 : SeedValid 1008 56 seedPair18 :=
  (((((((((((((seedStep1008_valid.join
    seedStep1012_valid).join
    seedStep1016_valid).join
    seedStep1020_valid).join
    seedStep1024_valid).join
    seedStep1028_valid).join
    seedStep1032_valid).join
    seedStep1036_valid).join
    seedStep1040_valid).join
    seedStep1044_valid).join
    seedStep1048_valid).join
    seedStep1052_valid).join
    seedStep1056_valid).join
    seedStep1060_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

