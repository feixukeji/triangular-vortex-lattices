import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 24. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1344 : SeedData := computeSeed% 1344 4
private theorem seedStep1344_valid : SeedValid 1344 4 seedStep1344 := by decide +kernel
private def seedStep1348 : SeedData := computeSeed% 1348 4
private theorem seedStep1348_valid : SeedValid 1348 4 seedStep1348 := by decide +kernel
private def seedStep1352 : SeedData := computeSeed% 1352 4
private theorem seedStep1352_valid : SeedValid 1352 4 seedStep1352 := by decide +kernel
private def seedStep1356 : SeedData := computeSeed% 1356 4
private theorem seedStep1356_valid : SeedValid 1356 4 seedStep1356 := by decide +kernel
private def seedStep1360 : SeedData := computeSeed% 1360 4
private theorem seedStep1360_valid : SeedValid 1360 4 seedStep1360 := by decide +kernel
private def seedStep1364 : SeedData := computeSeed% 1364 4
private theorem seedStep1364_valid : SeedValid 1364 4 seedStep1364 := by decide +kernel
private def seedStep1368 : SeedData := computeSeed% 1368 4
private theorem seedStep1368_valid : SeedValid 1368 4 seedStep1368 := by decide +kernel
private def seedStep1372 : SeedData := computeSeed% 1372 4
private theorem seedStep1372_valid : SeedValid 1372 4 seedStep1372 := by decide +kernel
private def seedStep1376 : SeedData := computeSeed% 1376 4
private theorem seedStep1376_valid : SeedValid 1376 4 seedStep1376 := by decide +kernel
private def seedStep1380 : SeedData := computeSeed% 1380 4
private theorem seedStep1380_valid : SeedValid 1380 4 seedStep1380 := by decide +kernel
private def seedStep1384 : SeedData := computeSeed% 1384 4
private theorem seedStep1384_valid : SeedValid 1384 4 seedStep1384 := by decide +kernel
private def seedStep1388 : SeedData := computeSeed% 1388 4
private theorem seedStep1388_valid : SeedValid 1388 4 seedStep1388 := by decide +kernel
private def seedStep1392 : SeedData := computeSeed% 1392 4
private theorem seedStep1392_valid : SeedValid 1392 4 seedStep1392 := by decide +kernel
private def seedStep1396 : SeedData := computeSeed% 1396 4
private theorem seedStep1396_valid : SeedValid 1396 4 seedStep1396 := by decide +kernel

def seedPair24 : SeedData :=
  seedStep1344 +
  seedStep1348 +
  seedStep1352 +
  seedStep1356 +
  seedStep1360 +
  seedStep1364 +
  seedStep1368 +
  seedStep1372 +
  seedStep1376 +
  seedStep1380 +
  seedStep1384 +
  seedStep1388 +
  seedStep1392 +
  seedStep1396

theorem seedPanel24 : SeedValid 1344 56 seedPair24 :=
  (((((((((((((seedStep1344_valid.join
    seedStep1348_valid).join
    seedStep1352_valid).join
    seedStep1356_valid).join
    seedStep1360_valid).join
    seedStep1364_valid).join
    seedStep1368_valid).join
    seedStep1372_valid).join
    seedStep1376_valid).join
    seedStep1380_valid).join
    seedStep1384_valid).join
    seedStep1388_valid).join
    seedStep1392_valid).join
    seedStep1396_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

