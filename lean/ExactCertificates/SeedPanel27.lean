import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 27. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1512 : SeedData := computeSeed% 1512 4
private theorem seedStep1512_valid : SeedValid 1512 4 seedStep1512 := by decide +kernel
private def seedStep1516 : SeedData := computeSeed% 1516 4
private theorem seedStep1516_valid : SeedValid 1516 4 seedStep1516 := by decide +kernel
private def seedStep1520 : SeedData := computeSeed% 1520 4
private theorem seedStep1520_valid : SeedValid 1520 4 seedStep1520 := by decide +kernel
private def seedStep1524 : SeedData := computeSeed% 1524 4
private theorem seedStep1524_valid : SeedValid 1524 4 seedStep1524 := by decide +kernel
private def seedStep1528 : SeedData := computeSeed% 1528 4
private theorem seedStep1528_valid : SeedValid 1528 4 seedStep1528 := by decide +kernel
private def seedStep1532 : SeedData := computeSeed% 1532 4
private theorem seedStep1532_valid : SeedValid 1532 4 seedStep1532 := by decide +kernel
private def seedStep1536 : SeedData := computeSeed% 1536 4
private theorem seedStep1536_valid : SeedValid 1536 4 seedStep1536 := by decide +kernel
private def seedStep1540 : SeedData := computeSeed% 1540 4
private theorem seedStep1540_valid : SeedValid 1540 4 seedStep1540 := by decide +kernel
private def seedStep1544 : SeedData := computeSeed% 1544 4
private theorem seedStep1544_valid : SeedValid 1544 4 seedStep1544 := by decide +kernel
private def seedStep1548 : SeedData := computeSeed% 1548 4
private theorem seedStep1548_valid : SeedValid 1548 4 seedStep1548 := by decide +kernel
private def seedStep1552 : SeedData := computeSeed% 1552 4
private theorem seedStep1552_valid : SeedValid 1552 4 seedStep1552 := by decide +kernel
private def seedStep1556 : SeedData := computeSeed% 1556 4
private theorem seedStep1556_valid : SeedValid 1556 4 seedStep1556 := by decide +kernel
private def seedStep1560 : SeedData := computeSeed% 1560 4
private theorem seedStep1560_valid : SeedValid 1560 4 seedStep1560 := by decide +kernel
private def seedStep1564 : SeedData := computeSeed% 1564 4
private theorem seedStep1564_valid : SeedValid 1564 4 seedStep1564 := by decide +kernel

def seedPair27 : SeedData :=
  seedStep1512 +
  seedStep1516 +
  seedStep1520 +
  seedStep1524 +
  seedStep1528 +
  seedStep1532 +
  seedStep1536 +
  seedStep1540 +
  seedStep1544 +
  seedStep1548 +
  seedStep1552 +
  seedStep1556 +
  seedStep1560 +
  seedStep1564

theorem seedPanel27 : SeedValid 1512 56 seedPair27 :=
  (((((((((((((seedStep1512_valid.join
    seedStep1516_valid).join
    seedStep1520_valid).join
    seedStep1524_valid).join
    seedStep1528_valid).join
    seedStep1532_valid).join
    seedStep1536_valid).join
    seedStep1540_valid).join
    seedStep1544_valid).join
    seedStep1548_valid).join
    seedStep1552_valid).join
    seedStep1556_valid).join
    seedStep1560_valid).join
    seedStep1564_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

