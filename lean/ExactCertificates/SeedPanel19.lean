import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 19. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1064 : SeedData := computeSeed% 1064 4
private theorem seedStep1064_valid : SeedValid 1064 4 seedStep1064 := by decide +kernel
private def seedStep1068 : SeedData := computeSeed% 1068 4
private theorem seedStep1068_valid : SeedValid 1068 4 seedStep1068 := by decide +kernel
private def seedStep1072 : SeedData := computeSeed% 1072 4
private theorem seedStep1072_valid : SeedValid 1072 4 seedStep1072 := by decide +kernel
private def seedStep1076 : SeedData := computeSeed% 1076 4
private theorem seedStep1076_valid : SeedValid 1076 4 seedStep1076 := by decide +kernel
private def seedStep1080 : SeedData := computeSeed% 1080 4
private theorem seedStep1080_valid : SeedValid 1080 4 seedStep1080 := by decide +kernel
private def seedStep1084 : SeedData := computeSeed% 1084 4
private theorem seedStep1084_valid : SeedValid 1084 4 seedStep1084 := by decide +kernel
private def seedStep1088 : SeedData := computeSeed% 1088 4
private theorem seedStep1088_valid : SeedValid 1088 4 seedStep1088 := by decide +kernel
private def seedStep1092 : SeedData := computeSeed% 1092 4
private theorem seedStep1092_valid : SeedValid 1092 4 seedStep1092 := by decide +kernel
private def seedStep1096 : SeedData := computeSeed% 1096 4
private theorem seedStep1096_valid : SeedValid 1096 4 seedStep1096 := by decide +kernel
private def seedStep1100 : SeedData := computeSeed% 1100 4
private theorem seedStep1100_valid : SeedValid 1100 4 seedStep1100 := by decide +kernel
private def seedStep1104 : SeedData := computeSeed% 1104 4
private theorem seedStep1104_valid : SeedValid 1104 4 seedStep1104 := by decide +kernel
private def seedStep1108 : SeedData := computeSeed% 1108 4
private theorem seedStep1108_valid : SeedValid 1108 4 seedStep1108 := by decide +kernel
private def seedStep1112 : SeedData := computeSeed% 1112 4
private theorem seedStep1112_valid : SeedValid 1112 4 seedStep1112 := by decide +kernel
private def seedStep1116 : SeedData := computeSeed% 1116 4
private theorem seedStep1116_valid : SeedValid 1116 4 seedStep1116 := by decide +kernel

def seedPair19 : SeedData :=
  seedStep1064 +
  seedStep1068 +
  seedStep1072 +
  seedStep1076 +
  seedStep1080 +
  seedStep1084 +
  seedStep1088 +
  seedStep1092 +
  seedStep1096 +
  seedStep1100 +
  seedStep1104 +
  seedStep1108 +
  seedStep1112 +
  seedStep1116

theorem seedPanel19 : SeedValid 1064 56 seedPair19 :=
  (((((((((((((seedStep1064_valid.join
    seedStep1068_valid).join
    seedStep1072_valid).join
    seedStep1076_valid).join
    seedStep1080_valid).join
    seedStep1084_valid).join
    seedStep1088_valid).join
    seedStep1092_valid).join
    seedStep1096_valid).join
    seedStep1100_valid).join
    seedStep1104_valid).join
    seedStep1108_valid).join
    seedStep1112_valid).join
    seedStep1116_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

