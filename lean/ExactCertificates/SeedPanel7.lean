import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 7. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep392 : SeedData := computeSeed% 392 4
private theorem seedStep392_valid : SeedValid 392 4 seedStep392 := by decide +kernel
private def seedStep396 : SeedData := computeSeed% 396 4
private theorem seedStep396_valid : SeedValid 396 4 seedStep396 := by decide +kernel
private def seedStep400 : SeedData := computeSeed% 400 4
private theorem seedStep400_valid : SeedValid 400 4 seedStep400 := by decide +kernel
private def seedStep404 : SeedData := computeSeed% 404 4
private theorem seedStep404_valid : SeedValid 404 4 seedStep404 := by decide +kernel
private def seedStep408 : SeedData := computeSeed% 408 4
private theorem seedStep408_valid : SeedValid 408 4 seedStep408 := by decide +kernel
private def seedStep412 : SeedData := computeSeed% 412 4
private theorem seedStep412_valid : SeedValid 412 4 seedStep412 := by decide +kernel
private def seedStep416 : SeedData := computeSeed% 416 4
private theorem seedStep416_valid : SeedValid 416 4 seedStep416 := by decide +kernel
private def seedStep420 : SeedData := computeSeed% 420 4
private theorem seedStep420_valid : SeedValid 420 4 seedStep420 := by decide +kernel
private def seedStep424 : SeedData := computeSeed% 424 4
private theorem seedStep424_valid : SeedValid 424 4 seedStep424 := by decide +kernel
private def seedStep428 : SeedData := computeSeed% 428 4
private theorem seedStep428_valid : SeedValid 428 4 seedStep428 := by decide +kernel
private def seedStep432 : SeedData := computeSeed% 432 4
private theorem seedStep432_valid : SeedValid 432 4 seedStep432 := by decide +kernel
private def seedStep436 : SeedData := computeSeed% 436 4
private theorem seedStep436_valid : SeedValid 436 4 seedStep436 := by decide +kernel
private def seedStep440 : SeedData := computeSeed% 440 4
private theorem seedStep440_valid : SeedValid 440 4 seedStep440 := by decide +kernel
private def seedStep444 : SeedData := computeSeed% 444 4
private theorem seedStep444_valid : SeedValid 444 4 seedStep444 := by decide +kernel

def seedPair7 : SeedData :=
  seedStep392 +
  seedStep396 +
  seedStep400 +
  seedStep404 +
  seedStep408 +
  seedStep412 +
  seedStep416 +
  seedStep420 +
  seedStep424 +
  seedStep428 +
  seedStep432 +
  seedStep436 +
  seedStep440 +
  seedStep444

theorem seedPanel7 : SeedValid 392 56 seedPair7 :=
  (((((((((((((seedStep392_valid.join
    seedStep396_valid).join
    seedStep400_valid).join
    seedStep404_valid).join
    seedStep408_valid).join
    seedStep412_valid).join
    seedStep416_valid).join
    seedStep420_valid).join
    seedStep424_valid).join
    seedStep428_valid).join
    seedStep432_valid).join
    seedStep436_valid).join
    seedStep440_valid).join
    seedStep444_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

