import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 29. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep1624 : SeedData := computeSeed% 1624 4
private theorem seedStep1624_valid : SeedValid 1624 4 seedStep1624 := by decide +kernel
private def seedStep1628 : SeedData := computeSeed% 1628 4
private theorem seedStep1628_valid : SeedValid 1628 4 seedStep1628 := by decide +kernel
private def seedStep1632 : SeedData := computeSeed% 1632 4
private theorem seedStep1632_valid : SeedValid 1632 4 seedStep1632 := by decide +kernel
private def seedStep1636 : SeedData := computeSeed% 1636 4
private theorem seedStep1636_valid : SeedValid 1636 4 seedStep1636 := by decide +kernel
private def seedStep1640 : SeedData := computeSeed% 1640 4
private theorem seedStep1640_valid : SeedValid 1640 4 seedStep1640 := by decide +kernel
private def seedStep1644 : SeedData := computeSeed% 1644 4
private theorem seedStep1644_valid : SeedValid 1644 4 seedStep1644 := by decide +kernel
private def seedStep1648 : SeedData := computeSeed% 1648 4
private theorem seedStep1648_valid : SeedValid 1648 4 seedStep1648 := by decide +kernel
private def seedStep1652 : SeedData := computeSeed% 1652 4
private theorem seedStep1652_valid : SeedValid 1652 4 seedStep1652 := by decide +kernel
private def seedStep1656 : SeedData := computeSeed% 1656 4
private theorem seedStep1656_valid : SeedValid 1656 4 seedStep1656 := by decide +kernel
private def seedStep1660 : SeedData := computeSeed% 1660 4
private theorem seedStep1660_valid : SeedValid 1660 4 seedStep1660 := by decide +kernel
private def seedStep1664 : SeedData := computeSeed% 1664 4
private theorem seedStep1664_valid : SeedValid 1664 4 seedStep1664 := by decide +kernel
private def seedStep1668 : SeedData := computeSeed% 1668 4
private theorem seedStep1668_valid : SeedValid 1668 4 seedStep1668 := by decide +kernel
private def seedStep1672 : SeedData := computeSeed% 1672 4
private theorem seedStep1672_valid : SeedValid 1672 4 seedStep1672 := by decide +kernel
private def seedStep1676 : SeedData := computeSeed% 1676 4
private theorem seedStep1676_valid : SeedValid 1676 4 seedStep1676 := by decide +kernel

def seedPair29 : SeedData :=
  seedStep1624 +
  seedStep1628 +
  seedStep1632 +
  seedStep1636 +
  seedStep1640 +
  seedStep1644 +
  seedStep1648 +
  seedStep1652 +
  seedStep1656 +
  seedStep1660 +
  seedStep1664 +
  seedStep1668 +
  seedStep1672 +
  seedStep1676

theorem seedPanel29 : SeedValid 1624 56 seedPair29 :=
  (((((((((((((seedStep1624_valid.join
    seedStep1628_valid).join
    seedStep1632_valid).join
    seedStep1636_valid).join
    seedStep1640_valid).join
    seedStep1644_valid).join
    seedStep1648_valid).join
    seedStep1652_valid).join
    seedStep1656_valid).join
    seedStep1660_valid).join
    seedStep1664_valid).join
    seedStep1668_valid).join
    seedStep1672_valid).join
    seedStep1676_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

