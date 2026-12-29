import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 20. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1120 : SeedData := computeSeed% 1120 4
private theorem seedStep1120_valid : SeedValid 1120 4 seedStep1120 := by decide +kernel
private def seedStep1124 : SeedData := computeSeed% 1124 4
private theorem seedStep1124_valid : SeedValid 1124 4 seedStep1124 := by decide +kernel
private def seedStep1128 : SeedData := computeSeed% 1128 4
private theorem seedStep1128_valid : SeedValid 1128 4 seedStep1128 := by decide +kernel
private def seedStep1132 : SeedData := computeSeed% 1132 4
private theorem seedStep1132_valid : SeedValid 1132 4 seedStep1132 := by decide +kernel
private def seedStep1136 : SeedData := computeSeed% 1136 4
private theorem seedStep1136_valid : SeedValid 1136 4 seedStep1136 := by decide +kernel
private def seedStep1140 : SeedData := computeSeed% 1140 4
private theorem seedStep1140_valid : SeedValid 1140 4 seedStep1140 := by decide +kernel
private def seedStep1144 : SeedData := computeSeed% 1144 4
private theorem seedStep1144_valid : SeedValid 1144 4 seedStep1144 := by decide +kernel
private def seedStep1148 : SeedData := computeSeed% 1148 4
private theorem seedStep1148_valid : SeedValid 1148 4 seedStep1148 := by decide +kernel
private def seedStep1152 : SeedData := computeSeed% 1152 4
private theorem seedStep1152_valid : SeedValid 1152 4 seedStep1152 := by decide +kernel
private def seedStep1156 : SeedData := computeSeed% 1156 4
private theorem seedStep1156_valid : SeedValid 1156 4 seedStep1156 := by decide +kernel
private def seedStep1160 : SeedData := computeSeed% 1160 4
private theorem seedStep1160_valid : SeedValid 1160 4 seedStep1160 := by decide +kernel
private def seedStep1164 : SeedData := computeSeed% 1164 4
private theorem seedStep1164_valid : SeedValid 1164 4 seedStep1164 := by decide +kernel
private def seedStep1168 : SeedData := computeSeed% 1168 4
private theorem seedStep1168_valid : SeedValid 1168 4 seedStep1168 := by decide +kernel
private def seedStep1172 : SeedData := computeSeed% 1172 4
private theorem seedStep1172_valid : SeedValid 1172 4 seedStep1172 := by decide +kernel

def seedPair20 : SeedData :=
  seedStep1120 +
  seedStep1124 +
  seedStep1128 +
  seedStep1132 +
  seedStep1136 +
  seedStep1140 +
  seedStep1144 +
  seedStep1148 +
  seedStep1152 +
  seedStep1156 +
  seedStep1160 +
  seedStep1164 +
  seedStep1168 +
  seedStep1172

theorem seedPanel20 : SeedValid 1120 56 seedPair20 :=
  (((((((((((((seedStep1120_valid.join
    seedStep1124_valid).join
    seedStep1128_valid).join
    seedStep1132_valid).join
    seedStep1136_valid).join
    seedStep1140_valid).join
    seedStep1144_valid).join
    seedStep1148_valid).join
    seedStep1152_valid).join
    seedStep1156_valid).join
    seedStep1160_valid).join
    seedStep1164_valid).join
    seedStep1168_valid).join
    seedStep1172_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

