import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 25. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1400 : SeedData := computeSeed% 1400 4
private theorem seedStep1400_valid : SeedValid 1400 4 seedStep1400 := by decide +kernel
private def seedStep1404 : SeedData := computeSeed% 1404 4
private theorem seedStep1404_valid : SeedValid 1404 4 seedStep1404 := by decide +kernel
private def seedStep1408 : SeedData := computeSeed% 1408 4
private theorem seedStep1408_valid : SeedValid 1408 4 seedStep1408 := by decide +kernel
private def seedStep1412 : SeedData := computeSeed% 1412 4
private theorem seedStep1412_valid : SeedValid 1412 4 seedStep1412 := by decide +kernel
private def seedStep1416 : SeedData := computeSeed% 1416 4
private theorem seedStep1416_valid : SeedValid 1416 4 seedStep1416 := by decide +kernel
private def seedStep1420 : SeedData := computeSeed% 1420 4
private theorem seedStep1420_valid : SeedValid 1420 4 seedStep1420 := by decide +kernel
private def seedStep1424 : SeedData := computeSeed% 1424 4
private theorem seedStep1424_valid : SeedValid 1424 4 seedStep1424 := by decide +kernel
private def seedStep1428 : SeedData := computeSeed% 1428 4
private theorem seedStep1428_valid : SeedValid 1428 4 seedStep1428 := by decide +kernel
private def seedStep1432 : SeedData := computeSeed% 1432 4
private theorem seedStep1432_valid : SeedValid 1432 4 seedStep1432 := by decide +kernel
private def seedStep1436 : SeedData := computeSeed% 1436 4
private theorem seedStep1436_valid : SeedValid 1436 4 seedStep1436 := by decide +kernel
private def seedStep1440 : SeedData := computeSeed% 1440 4
private theorem seedStep1440_valid : SeedValid 1440 4 seedStep1440 := by decide +kernel
private def seedStep1444 : SeedData := computeSeed% 1444 4
private theorem seedStep1444_valid : SeedValid 1444 4 seedStep1444 := by decide +kernel
private def seedStep1448 : SeedData := computeSeed% 1448 4
private theorem seedStep1448_valid : SeedValid 1448 4 seedStep1448 := by decide +kernel
private def seedStep1452 : SeedData := computeSeed% 1452 4
private theorem seedStep1452_valid : SeedValid 1452 4 seedStep1452 := by decide +kernel

def seedPair25 : SeedData :=
  seedStep1400 +
  seedStep1404 +
  seedStep1408 +
  seedStep1412 +
  seedStep1416 +
  seedStep1420 +
  seedStep1424 +
  seedStep1428 +
  seedStep1432 +
  seedStep1436 +
  seedStep1440 +
  seedStep1444 +
  seedStep1448 +
  seedStep1452

theorem seedPanel25 : SeedValid 1400 56 seedPair25 :=
  (((((((((((((seedStep1400_valid.join
    seedStep1404_valid).join
    seedStep1408_valid).join
    seedStep1412_valid).join
    seedStep1416_valid).join
    seedStep1420_valid).join
    seedStep1424_valid).join
    seedStep1428_valid).join
    seedStep1432_valid).join
    seedStep1436_valid).join
    seedStep1440_valid).join
    seedStep1444_valid).join
    seedStep1448_valid).join
    seedStep1452_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

