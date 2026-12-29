import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 9. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep504 : SeedData := computeSeed% 504 4
private theorem seedStep504_valid : SeedValid 504 4 seedStep504 := by decide +kernel
private def seedStep508 : SeedData := computeSeed% 508 4
private theorem seedStep508_valid : SeedValid 508 4 seedStep508 := by decide +kernel
private def seedStep512 : SeedData := computeSeed% 512 4
private theorem seedStep512_valid : SeedValid 512 4 seedStep512 := by decide +kernel
private def seedStep516 : SeedData := computeSeed% 516 4
private theorem seedStep516_valid : SeedValid 516 4 seedStep516 := by decide +kernel
private def seedStep520 : SeedData := computeSeed% 520 4
private theorem seedStep520_valid : SeedValid 520 4 seedStep520 := by decide +kernel
private def seedStep524 : SeedData := computeSeed% 524 4
private theorem seedStep524_valid : SeedValid 524 4 seedStep524 := by decide +kernel
private def seedStep528 : SeedData := computeSeed% 528 4
private theorem seedStep528_valid : SeedValid 528 4 seedStep528 := by decide +kernel
private def seedStep532 : SeedData := computeSeed% 532 4
private theorem seedStep532_valid : SeedValid 532 4 seedStep532 := by decide +kernel
private def seedStep536 : SeedData := computeSeed% 536 4
private theorem seedStep536_valid : SeedValid 536 4 seedStep536 := by decide +kernel
private def seedStep540 : SeedData := computeSeed% 540 4
private theorem seedStep540_valid : SeedValid 540 4 seedStep540 := by decide +kernel
private def seedStep544 : SeedData := computeSeed% 544 4
private theorem seedStep544_valid : SeedValid 544 4 seedStep544 := by decide +kernel
private def seedStep548 : SeedData := computeSeed% 548 4
private theorem seedStep548_valid : SeedValid 548 4 seedStep548 := by decide +kernel
private def seedStep552 : SeedData := computeSeed% 552 4
private theorem seedStep552_valid : SeedValid 552 4 seedStep552 := by decide +kernel
private def seedStep556 : SeedData := computeSeed% 556 4
private theorem seedStep556_valid : SeedValid 556 4 seedStep556 := by decide +kernel

def seedPair9 : SeedData :=
  seedStep504 +
  seedStep508 +
  seedStep512 +
  seedStep516 +
  seedStep520 +
  seedStep524 +
  seedStep528 +
  seedStep532 +
  seedStep536 +
  seedStep540 +
  seedStep544 +
  seedStep548 +
  seedStep552 +
  seedStep556

theorem seedPanel9 : SeedValid 504 56 seedPair9 :=
  (((((((((((((seedStep504_valid.join
    seedStep508_valid).join
    seedStep512_valid).join
    seedStep516_valid).join
    seedStep520_valid).join
    seedStep524_valid).join
    seedStep528_valid).join
    seedStep532_valid).join
    seedStep536_valid).join
    seedStep540_valid).join
    seedStep544_valid).join
    seedStep548_valid).join
    seedStep552_valid).join
    seedStep556_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

