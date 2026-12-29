import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 16. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep896 : SeedData := computeSeed% 896 4
private theorem seedStep896_valid : SeedValid 896 4 seedStep896 := by decide +kernel
private def seedStep900 : SeedData := computeSeed% 900 4
private theorem seedStep900_valid : SeedValid 900 4 seedStep900 := by decide +kernel
private def seedStep904 : SeedData := computeSeed% 904 4
private theorem seedStep904_valid : SeedValid 904 4 seedStep904 := by decide +kernel
private def seedStep908 : SeedData := computeSeed% 908 4
private theorem seedStep908_valid : SeedValid 908 4 seedStep908 := by decide +kernel
private def seedStep912 : SeedData := computeSeed% 912 4
private theorem seedStep912_valid : SeedValid 912 4 seedStep912 := by decide +kernel
private def seedStep916 : SeedData := computeSeed% 916 4
private theorem seedStep916_valid : SeedValid 916 4 seedStep916 := by decide +kernel
private def seedStep920 : SeedData := computeSeed% 920 4
private theorem seedStep920_valid : SeedValid 920 4 seedStep920 := by decide +kernel
private def seedStep924 : SeedData := computeSeed% 924 4
private theorem seedStep924_valid : SeedValid 924 4 seedStep924 := by decide +kernel
private def seedStep928 : SeedData := computeSeed% 928 4
private theorem seedStep928_valid : SeedValid 928 4 seedStep928 := by decide +kernel
private def seedStep932 : SeedData := computeSeed% 932 4
private theorem seedStep932_valid : SeedValid 932 4 seedStep932 := by decide +kernel
private def seedStep936 : SeedData := computeSeed% 936 4
private theorem seedStep936_valid : SeedValid 936 4 seedStep936 := by decide +kernel
private def seedStep940 : SeedData := computeSeed% 940 4
private theorem seedStep940_valid : SeedValid 940 4 seedStep940 := by decide +kernel
private def seedStep944 : SeedData := computeSeed% 944 4
private theorem seedStep944_valid : SeedValid 944 4 seedStep944 := by decide +kernel
private def seedStep948 : SeedData := computeSeed% 948 4
private theorem seedStep948_valid : SeedValid 948 4 seedStep948 := by decide +kernel

def seedPair16 : SeedData :=
  seedStep896 +
  seedStep900 +
  seedStep904 +
  seedStep908 +
  seedStep912 +
  seedStep916 +
  seedStep920 +
  seedStep924 +
  seedStep928 +
  seedStep932 +
  seedStep936 +
  seedStep940 +
  seedStep944 +
  seedStep948

theorem seedPanel16 : SeedValid 896 56 seedPair16 :=
  (((((((((((((seedStep896_valid.join
    seedStep900_valid).join
    seedStep904_valid).join
    seedStep908_valid).join
    seedStep912_valid).join
    seedStep916_valid).join
    seedStep920_valid).join
    seedStep924_valid).join
    seedStep928_valid).join
    seedStep932_valid).join
    seedStep936_valid).join
    seedStep940_valid).join
    seedStep944_valid).join
    seedStep948_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

