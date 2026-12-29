import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 26. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1456 : SeedData := computeSeed% 1456 4
private theorem seedStep1456_valid : SeedValid 1456 4 seedStep1456 := by decide +kernel
private def seedStep1460 : SeedData := computeSeed% 1460 4
private theorem seedStep1460_valid : SeedValid 1460 4 seedStep1460 := by decide +kernel
private def seedStep1464 : SeedData := computeSeed% 1464 4
private theorem seedStep1464_valid : SeedValid 1464 4 seedStep1464 := by decide +kernel
private def seedStep1468 : SeedData := computeSeed% 1468 4
private theorem seedStep1468_valid : SeedValid 1468 4 seedStep1468 := by decide +kernel
private def seedStep1472 : SeedData := computeSeed% 1472 4
private theorem seedStep1472_valid : SeedValid 1472 4 seedStep1472 := by decide +kernel
private def seedStep1476 : SeedData := computeSeed% 1476 4
private theorem seedStep1476_valid : SeedValid 1476 4 seedStep1476 := by decide +kernel
private def seedStep1480 : SeedData := computeSeed% 1480 4
private theorem seedStep1480_valid : SeedValid 1480 4 seedStep1480 := by decide +kernel
private def seedStep1484 : SeedData := computeSeed% 1484 4
private theorem seedStep1484_valid : SeedValid 1484 4 seedStep1484 := by decide +kernel
private def seedStep1488 : SeedData := computeSeed% 1488 4
private theorem seedStep1488_valid : SeedValid 1488 4 seedStep1488 := by decide +kernel
private def seedStep1492 : SeedData := computeSeed% 1492 4
private theorem seedStep1492_valid : SeedValid 1492 4 seedStep1492 := by decide +kernel
private def seedStep1496 : SeedData := computeSeed% 1496 4
private theorem seedStep1496_valid : SeedValid 1496 4 seedStep1496 := by decide +kernel
private def seedStep1500 : SeedData := computeSeed% 1500 4
private theorem seedStep1500_valid : SeedValid 1500 4 seedStep1500 := by decide +kernel
private def seedStep1504 : SeedData := computeSeed% 1504 4
private theorem seedStep1504_valid : SeedValid 1504 4 seedStep1504 := by decide +kernel
private def seedStep1508 : SeedData := computeSeed% 1508 4
private theorem seedStep1508_valid : SeedValid 1508 4 seedStep1508 := by decide +kernel

def seedPair26 : SeedData :=
  seedStep1456 +
  seedStep1460 +
  seedStep1464 +
  seedStep1468 +
  seedStep1472 +
  seedStep1476 +
  seedStep1480 +
  seedStep1484 +
  seedStep1488 +
  seedStep1492 +
  seedStep1496 +
  seedStep1500 +
  seedStep1504 +
  seedStep1508

theorem seedPanel26 : SeedValid 1456 56 seedPair26 :=
  (((((((((((((seedStep1456_valid.join
    seedStep1460_valid).join
    seedStep1464_valid).join
    seedStep1468_valid).join
    seedStep1472_valid).join
    seedStep1476_valid).join
    seedStep1480_valid).join
    seedStep1484_valid).join
    seedStep1488_valid).join
    seedStep1492_valid).join
    seedStep1496_valid).join
    seedStep1500_valid).join
    seedStep1504_valid).join
    seedStep1508_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

