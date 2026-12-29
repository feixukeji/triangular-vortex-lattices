import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 28. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1568 : SeedData := computeSeed% 1568 4
private theorem seedStep1568_valid : SeedValid 1568 4 seedStep1568 := by decide +kernel
private def seedStep1572 : SeedData := computeSeed% 1572 4
private theorem seedStep1572_valid : SeedValid 1572 4 seedStep1572 := by decide +kernel
private def seedStep1576 : SeedData := computeSeed% 1576 4
private theorem seedStep1576_valid : SeedValid 1576 4 seedStep1576 := by decide +kernel
private def seedStep1580 : SeedData := computeSeed% 1580 4
private theorem seedStep1580_valid : SeedValid 1580 4 seedStep1580 := by decide +kernel
private def seedStep1584 : SeedData := computeSeed% 1584 4
private theorem seedStep1584_valid : SeedValid 1584 4 seedStep1584 := by decide +kernel
private def seedStep1588 : SeedData := computeSeed% 1588 4
private theorem seedStep1588_valid : SeedValid 1588 4 seedStep1588 := by decide +kernel
private def seedStep1592 : SeedData := computeSeed% 1592 4
private theorem seedStep1592_valid : SeedValid 1592 4 seedStep1592 := by decide +kernel
private def seedStep1596 : SeedData := computeSeed% 1596 4
private theorem seedStep1596_valid : SeedValid 1596 4 seedStep1596 := by decide +kernel
private def seedStep1600 : SeedData := computeSeed% 1600 4
private theorem seedStep1600_valid : SeedValid 1600 4 seedStep1600 := by decide +kernel
private def seedStep1604 : SeedData := computeSeed% 1604 4
private theorem seedStep1604_valid : SeedValid 1604 4 seedStep1604 := by decide +kernel
private def seedStep1608 : SeedData := computeSeed% 1608 4
private theorem seedStep1608_valid : SeedValid 1608 4 seedStep1608 := by decide +kernel
private def seedStep1612 : SeedData := computeSeed% 1612 4
private theorem seedStep1612_valid : SeedValid 1612 4 seedStep1612 := by decide +kernel
private def seedStep1616 : SeedData := computeSeed% 1616 4
private theorem seedStep1616_valid : SeedValid 1616 4 seedStep1616 := by decide +kernel
private def seedStep1620 : SeedData := computeSeed% 1620 4
private theorem seedStep1620_valid : SeedValid 1620 4 seedStep1620 := by decide +kernel

def seedPair28 : SeedData :=
  seedStep1568 +
  seedStep1572 +
  seedStep1576 +
  seedStep1580 +
  seedStep1584 +
  seedStep1588 +
  seedStep1592 +
  seedStep1596 +
  seedStep1600 +
  seedStep1604 +
  seedStep1608 +
  seedStep1612 +
  seedStep1616 +
  seedStep1620

theorem seedPanel28 : SeedValid 1568 56 seedPair28 :=
  (((((((((((((seedStep1568_valid.join
    seedStep1572_valid).join
    seedStep1576_valid).join
    seedStep1580_valid).join
    seedStep1584_valid).join
    seedStep1588_valid).join
    seedStep1592_valid).join
    seedStep1596_valid).join
    seedStep1600_valid).join
    seedStep1604_valid).join
    seedStep1608_valid).join
    seedStep1612_valid).join
    seedStep1616_valid).join
    seedStep1620_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

