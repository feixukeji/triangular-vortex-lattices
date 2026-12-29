import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 8. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep448 : SeedData := computeSeed% 448 4
private theorem seedStep448_valid : SeedValid 448 4 seedStep448 := by decide +kernel
private def seedStep452 : SeedData := computeSeed% 452 4
private theorem seedStep452_valid : SeedValid 452 4 seedStep452 := by decide +kernel
private def seedStep456 : SeedData := computeSeed% 456 4
private theorem seedStep456_valid : SeedValid 456 4 seedStep456 := by decide +kernel
private def seedStep460 : SeedData := computeSeed% 460 4
private theorem seedStep460_valid : SeedValid 460 4 seedStep460 := by decide +kernel
private def seedStep464 : SeedData := computeSeed% 464 4
private theorem seedStep464_valid : SeedValid 464 4 seedStep464 := by decide +kernel
private def seedStep468 : SeedData := computeSeed% 468 4
private theorem seedStep468_valid : SeedValid 468 4 seedStep468 := by decide +kernel
private def seedStep472 : SeedData := computeSeed% 472 4
private theorem seedStep472_valid : SeedValid 472 4 seedStep472 := by decide +kernel
private def seedStep476 : SeedData := computeSeed% 476 4
private theorem seedStep476_valid : SeedValid 476 4 seedStep476 := by decide +kernel
private def seedStep480 : SeedData := computeSeed% 480 4
private theorem seedStep480_valid : SeedValid 480 4 seedStep480 := by decide +kernel
private def seedStep484 : SeedData := computeSeed% 484 4
private theorem seedStep484_valid : SeedValid 484 4 seedStep484 := by decide +kernel
private def seedStep488 : SeedData := computeSeed% 488 4
private theorem seedStep488_valid : SeedValid 488 4 seedStep488 := by decide +kernel
private def seedStep492 : SeedData := computeSeed% 492 4
private theorem seedStep492_valid : SeedValid 492 4 seedStep492 := by decide +kernel
private def seedStep496 : SeedData := computeSeed% 496 4
private theorem seedStep496_valid : SeedValid 496 4 seedStep496 := by decide +kernel
private def seedStep500 : SeedData := computeSeed% 500 4
private theorem seedStep500_valid : SeedValid 500 4 seedStep500 := by decide +kernel

def seedPair8 : SeedData :=
  seedStep448 +
  seedStep452 +
  seedStep456 +
  seedStep460 +
  seedStep464 +
  seedStep468 +
  seedStep472 +
  seedStep476 +
  seedStep480 +
  seedStep484 +
  seedStep488 +
  seedStep492 +
  seedStep496 +
  seedStep500

theorem seedPanel8 : SeedValid 448 56 seedPair8 :=
  (((((((((((((seedStep448_valid.join
    seedStep452_valid).join
    seedStep456_valid).join
    seedStep460_valid).join
    seedStep464_valid).join
    seedStep468_valid).join
    seedStep472_valid).join
    seedStep476_valid).join
    seedStep480_valid).join
    seedStep484_valid).join
    seedStep488_valid).join
    seedStep492_valid).join
    seedStep496_valid).join
    seedStep500_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

