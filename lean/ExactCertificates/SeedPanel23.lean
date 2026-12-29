import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 23. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1288 : SeedData := computeSeed% 1288 4
private theorem seedStep1288_valid : SeedValid 1288 4 seedStep1288 := by decide +kernel
private def seedStep1292 : SeedData := computeSeed% 1292 4
private theorem seedStep1292_valid : SeedValid 1292 4 seedStep1292 := by decide +kernel
private def seedStep1296 : SeedData := computeSeed% 1296 4
private theorem seedStep1296_valid : SeedValid 1296 4 seedStep1296 := by decide +kernel
private def seedStep1300 : SeedData := computeSeed% 1300 4
private theorem seedStep1300_valid : SeedValid 1300 4 seedStep1300 := by decide +kernel
private def seedStep1304 : SeedData := computeSeed% 1304 4
private theorem seedStep1304_valid : SeedValid 1304 4 seedStep1304 := by decide +kernel
private def seedStep1308 : SeedData := computeSeed% 1308 4
private theorem seedStep1308_valid : SeedValid 1308 4 seedStep1308 := by decide +kernel
private def seedStep1312 : SeedData := computeSeed% 1312 4
private theorem seedStep1312_valid : SeedValid 1312 4 seedStep1312 := by decide +kernel
private def seedStep1316 : SeedData := computeSeed% 1316 4
private theorem seedStep1316_valid : SeedValid 1316 4 seedStep1316 := by decide +kernel
private def seedStep1320 : SeedData := computeSeed% 1320 4
private theorem seedStep1320_valid : SeedValid 1320 4 seedStep1320 := by decide +kernel
private def seedStep1324 : SeedData := computeSeed% 1324 4
private theorem seedStep1324_valid : SeedValid 1324 4 seedStep1324 := by decide +kernel
private def seedStep1328 : SeedData := computeSeed% 1328 4
private theorem seedStep1328_valid : SeedValid 1328 4 seedStep1328 := by decide +kernel
private def seedStep1332 : SeedData := computeSeed% 1332 4
private theorem seedStep1332_valid : SeedValid 1332 4 seedStep1332 := by decide +kernel
private def seedStep1336 : SeedData := computeSeed% 1336 4
private theorem seedStep1336_valid : SeedValid 1336 4 seedStep1336 := by decide +kernel
private def seedStep1340 : SeedData := computeSeed% 1340 4
private theorem seedStep1340_valid : SeedValid 1340 4 seedStep1340 := by decide +kernel

def seedPair23 : SeedData :=
  seedStep1288 +
  seedStep1292 +
  seedStep1296 +
  seedStep1300 +
  seedStep1304 +
  seedStep1308 +
  seedStep1312 +
  seedStep1316 +
  seedStep1320 +
  seedStep1324 +
  seedStep1328 +
  seedStep1332 +
  seedStep1336 +
  seedStep1340

theorem seedPanel23 : SeedValid 1288 56 seedPair23 :=
  (((((((((((((seedStep1288_valid.join
    seedStep1292_valid).join
    seedStep1296_valid).join
    seedStep1300_valid).join
    seedStep1304_valid).join
    seedStep1308_valid).join
    seedStep1312_valid).join
    seedStep1316_valid).join
    seedStep1320_valid).join
    seedStep1324_valid).join
    seedStep1328_valid).join
    seedStep1332_valid).join
    seedStep1336_valid).join
    seedStep1340_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

