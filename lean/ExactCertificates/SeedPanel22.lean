import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 22. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1232 : SeedData := computeSeed% 1232 4
private theorem seedStep1232_valid : SeedValid 1232 4 seedStep1232 := by decide +kernel
private def seedStep1236 : SeedData := computeSeed% 1236 4
private theorem seedStep1236_valid : SeedValid 1236 4 seedStep1236 := by decide +kernel
private def seedStep1240 : SeedData := computeSeed% 1240 4
private theorem seedStep1240_valid : SeedValid 1240 4 seedStep1240 := by decide +kernel
private def seedStep1244 : SeedData := computeSeed% 1244 4
private theorem seedStep1244_valid : SeedValid 1244 4 seedStep1244 := by decide +kernel
private def seedStep1248 : SeedData := computeSeed% 1248 4
private theorem seedStep1248_valid : SeedValid 1248 4 seedStep1248 := by decide +kernel
private def seedStep1252 : SeedData := computeSeed% 1252 4
private theorem seedStep1252_valid : SeedValid 1252 4 seedStep1252 := by decide +kernel
private def seedStep1256 : SeedData := computeSeed% 1256 4
private theorem seedStep1256_valid : SeedValid 1256 4 seedStep1256 := by decide +kernel
private def seedStep1260 : SeedData := computeSeed% 1260 4
private theorem seedStep1260_valid : SeedValid 1260 4 seedStep1260 := by decide +kernel
private def seedStep1264 : SeedData := computeSeed% 1264 4
private theorem seedStep1264_valid : SeedValid 1264 4 seedStep1264 := by decide +kernel
private def seedStep1268 : SeedData := computeSeed% 1268 4
private theorem seedStep1268_valid : SeedValid 1268 4 seedStep1268 := by decide +kernel
private def seedStep1272 : SeedData := computeSeed% 1272 4
private theorem seedStep1272_valid : SeedValid 1272 4 seedStep1272 := by decide +kernel
private def seedStep1276 : SeedData := computeSeed% 1276 4
private theorem seedStep1276_valid : SeedValid 1276 4 seedStep1276 := by decide +kernel
private def seedStep1280 : SeedData := computeSeed% 1280 4
private theorem seedStep1280_valid : SeedValid 1280 4 seedStep1280 := by decide +kernel
private def seedStep1284 : SeedData := computeSeed% 1284 4
private theorem seedStep1284_valid : SeedValid 1284 4 seedStep1284 := by decide +kernel

def seedPair22 : SeedData :=
  seedStep1232 +
  seedStep1236 +
  seedStep1240 +
  seedStep1244 +
  seedStep1248 +
  seedStep1252 +
  seedStep1256 +
  seedStep1260 +
  seedStep1264 +
  seedStep1268 +
  seedStep1272 +
  seedStep1276 +
  seedStep1280 +
  seedStep1284

theorem seedPanel22 : SeedValid 1232 56 seedPair22 :=
  (((((((((((((seedStep1232_valid.join
    seedStep1236_valid).join
    seedStep1240_valid).join
    seedStep1244_valid).join
    seedStep1248_valid).join
    seedStep1252_valid).join
    seedStep1256_valid).join
    seedStep1260_valid).join
    seedStep1264_valid).join
    seedStep1268_valid).join
    seedStep1272_valid).join
    seedStep1276_valid).join
    seedStep1280_valid).join
    seedStep1284_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

