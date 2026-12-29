import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 21. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1176 : SeedData := computeSeed% 1176 4
private theorem seedStep1176_valid : SeedValid 1176 4 seedStep1176 := by decide +kernel
private def seedStep1180 : SeedData := computeSeed% 1180 4
private theorem seedStep1180_valid : SeedValid 1180 4 seedStep1180 := by decide +kernel
private def seedStep1184 : SeedData := computeSeed% 1184 4
private theorem seedStep1184_valid : SeedValid 1184 4 seedStep1184 := by decide +kernel
private def seedStep1188 : SeedData := computeSeed% 1188 4
private theorem seedStep1188_valid : SeedValid 1188 4 seedStep1188 := by decide +kernel
private def seedStep1192 : SeedData := computeSeed% 1192 4
private theorem seedStep1192_valid : SeedValid 1192 4 seedStep1192 := by decide +kernel
private def seedStep1196 : SeedData := computeSeed% 1196 4
private theorem seedStep1196_valid : SeedValid 1196 4 seedStep1196 := by decide +kernel
private def seedStep1200 : SeedData := computeSeed% 1200 4
private theorem seedStep1200_valid : SeedValid 1200 4 seedStep1200 := by decide +kernel
private def seedStep1204 : SeedData := computeSeed% 1204 4
private theorem seedStep1204_valid : SeedValid 1204 4 seedStep1204 := by decide +kernel
private def seedStep1208 : SeedData := computeSeed% 1208 4
private theorem seedStep1208_valid : SeedValid 1208 4 seedStep1208 := by decide +kernel
private def seedStep1212 : SeedData := computeSeed% 1212 4
private theorem seedStep1212_valid : SeedValid 1212 4 seedStep1212 := by decide +kernel
private def seedStep1216 : SeedData := computeSeed% 1216 4
private theorem seedStep1216_valid : SeedValid 1216 4 seedStep1216 := by decide +kernel
private def seedStep1220 : SeedData := computeSeed% 1220 4
private theorem seedStep1220_valid : SeedValid 1220 4 seedStep1220 := by decide +kernel
private def seedStep1224 : SeedData := computeSeed% 1224 4
private theorem seedStep1224_valid : SeedValid 1224 4 seedStep1224 := by decide +kernel
private def seedStep1228 : SeedData := computeSeed% 1228 4
private theorem seedStep1228_valid : SeedValid 1228 4 seedStep1228 := by decide +kernel

def seedPair21 : SeedData :=
  seedStep1176 +
  seedStep1180 +
  seedStep1184 +
  seedStep1188 +
  seedStep1192 +
  seedStep1196 +
  seedStep1200 +
  seedStep1204 +
  seedStep1208 +
  seedStep1212 +
  seedStep1216 +
  seedStep1220 +
  seedStep1224 +
  seedStep1228

theorem seedPanel21 : SeedValid 1176 56 seedPair21 :=
  (((((((((((((seedStep1176_valid.join
    seedStep1180_valid).join
    seedStep1184_valid).join
    seedStep1188_valid).join
    seedStep1192_valid).join
    seedStep1196_valid).join
    seedStep1200_valid).join
    seedStep1204_valid).join
    seedStep1208_valid).join
    seedStep1212_valid).join
    seedStep1216_valid).join
    seedStep1220_valid).join
    seedStep1224_valid).join
    seedStep1228_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

