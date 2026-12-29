import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 6. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep336 : SeedData := computeSeed% 336 4
private theorem seedStep336_valid : SeedValid 336 4 seedStep336 := by decide +kernel
private def seedStep340 : SeedData := computeSeed% 340 4
private theorem seedStep340_valid : SeedValid 340 4 seedStep340 := by decide +kernel
private def seedStep344 : SeedData := computeSeed% 344 4
private theorem seedStep344_valid : SeedValid 344 4 seedStep344 := by decide +kernel
private def seedStep348 : SeedData := computeSeed% 348 4
private theorem seedStep348_valid : SeedValid 348 4 seedStep348 := by decide +kernel
private def seedStep352 : SeedData := computeSeed% 352 4
private theorem seedStep352_valid : SeedValid 352 4 seedStep352 := by decide +kernel
private def seedStep356 : SeedData := computeSeed% 356 4
private theorem seedStep356_valid : SeedValid 356 4 seedStep356 := by decide +kernel
private def seedStep360 : SeedData := computeSeed% 360 4
private theorem seedStep360_valid : SeedValid 360 4 seedStep360 := by decide +kernel
private def seedStep364 : SeedData := computeSeed% 364 4
private theorem seedStep364_valid : SeedValid 364 4 seedStep364 := by decide +kernel
private def seedStep368 : SeedData := computeSeed% 368 4
private theorem seedStep368_valid : SeedValid 368 4 seedStep368 := by decide +kernel
private def seedStep372 : SeedData := computeSeed% 372 4
private theorem seedStep372_valid : SeedValid 372 4 seedStep372 := by decide +kernel
private def seedStep376 : SeedData := computeSeed% 376 4
private theorem seedStep376_valid : SeedValid 376 4 seedStep376 := by decide +kernel
private def seedStep380 : SeedData := computeSeed% 380 4
private theorem seedStep380_valid : SeedValid 380 4 seedStep380 := by decide +kernel
private def seedStep384 : SeedData := computeSeed% 384 4
private theorem seedStep384_valid : SeedValid 384 4 seedStep384 := by decide +kernel
private def seedStep388 : SeedData := computeSeed% 388 4
private theorem seedStep388_valid : SeedValid 388 4 seedStep388 := by decide +kernel

def seedPair6 : SeedData :=
  seedStep336 +
  seedStep340 +
  seedStep344 +
  seedStep348 +
  seedStep352 +
  seedStep356 +
  seedStep360 +
  seedStep364 +
  seedStep368 +
  seedStep372 +
  seedStep376 +
  seedStep380 +
  seedStep384 +
  seedStep388

theorem seedPanel6 : SeedValid 336 56 seedPair6 :=
  (((((((((((((seedStep336_valid.join
    seedStep340_valid).join
    seedStep344_valid).join
    seedStep348_valid).join
    seedStep352_valid).join
    seedStep356_valid).join
    seedStep360_valid).join
    seedStep364_valid).join
    seedStep368_valid).join
    seedStep372_valid).join
    seedStep376_valid).join
    seedStep380_valid).join
    seedStep384_valid).join
    seedStep388_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

