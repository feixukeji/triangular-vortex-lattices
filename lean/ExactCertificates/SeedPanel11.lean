import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 11. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep616 : SeedData := computeSeed% 616 4
private theorem seedStep616_valid : SeedValid 616 4 seedStep616 := by decide +kernel
private def seedStep620 : SeedData := computeSeed% 620 4
private theorem seedStep620_valid : SeedValid 620 4 seedStep620 := by decide +kernel
private def seedStep624 : SeedData := computeSeed% 624 4
private theorem seedStep624_valid : SeedValid 624 4 seedStep624 := by decide +kernel
private def seedStep628 : SeedData := computeSeed% 628 4
private theorem seedStep628_valid : SeedValid 628 4 seedStep628 := by decide +kernel
private def seedStep632 : SeedData := computeSeed% 632 4
private theorem seedStep632_valid : SeedValid 632 4 seedStep632 := by decide +kernel
private def seedStep636 : SeedData := computeSeed% 636 4
private theorem seedStep636_valid : SeedValid 636 4 seedStep636 := by decide +kernel
private def seedStep640 : SeedData := computeSeed% 640 4
private theorem seedStep640_valid : SeedValid 640 4 seedStep640 := by decide +kernel
private def seedStep644 : SeedData := computeSeed% 644 4
private theorem seedStep644_valid : SeedValid 644 4 seedStep644 := by decide +kernel
private def seedStep648 : SeedData := computeSeed% 648 4
private theorem seedStep648_valid : SeedValid 648 4 seedStep648 := by decide +kernel
private def seedStep652 : SeedData := computeSeed% 652 4
private theorem seedStep652_valid : SeedValid 652 4 seedStep652 := by decide +kernel
private def seedStep656 : SeedData := computeSeed% 656 4
private theorem seedStep656_valid : SeedValid 656 4 seedStep656 := by decide +kernel
private def seedStep660 : SeedData := computeSeed% 660 4
private theorem seedStep660_valid : SeedValid 660 4 seedStep660 := by decide +kernel
private def seedStep664 : SeedData := computeSeed% 664 4
private theorem seedStep664_valid : SeedValid 664 4 seedStep664 := by decide +kernel
private def seedStep668 : SeedData := computeSeed% 668 4
private theorem seedStep668_valid : SeedValid 668 4 seedStep668 := by decide +kernel

def seedPair11 : SeedData :=
  seedStep616 +
  seedStep620 +
  seedStep624 +
  seedStep628 +
  seedStep632 +
  seedStep636 +
  seedStep640 +
  seedStep644 +
  seedStep648 +
  seedStep652 +
  seedStep656 +
  seedStep660 +
  seedStep664 +
  seedStep668

theorem seedPanel11 : SeedValid 616 56 seedPair11 :=
  (((((((((((((seedStep616_valid.join
    seedStep620_valid).join
    seedStep624_valid).join
    seedStep628_valid).join
    seedStep632_valid).join
    seedStep636_valid).join
    seedStep640_valid).join
    seedStep644_valid).join
    seedStep648_valid).join
    seedStep652_valid).join
    seedStep656_valid).join
    seedStep660_valid).join
    seedStep664_valid).join
    seedStep668_valid)

end TriangularVortexLattices.ExactCertificates.Bounds
