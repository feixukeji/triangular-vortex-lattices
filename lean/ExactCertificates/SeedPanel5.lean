import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 5. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep280 : SeedData := computeSeed% 280 4
private theorem seedStep280_valid : SeedValid 280 4 seedStep280 := by decide +kernel
private def seedStep284 : SeedData := computeSeed% 284 4
private theorem seedStep284_valid : SeedValid 284 4 seedStep284 := by decide +kernel
private def seedStep288 : SeedData := computeSeed% 288 4
private theorem seedStep288_valid : SeedValid 288 4 seedStep288 := by decide +kernel
private def seedStep292 : SeedData := computeSeed% 292 4
private theorem seedStep292_valid : SeedValid 292 4 seedStep292 := by decide +kernel
private def seedStep296 : SeedData := computeSeed% 296 4
private theorem seedStep296_valid : SeedValid 296 4 seedStep296 := by decide +kernel
private def seedStep300 : SeedData := computeSeed% 300 4
private theorem seedStep300_valid : SeedValid 300 4 seedStep300 := by decide +kernel
private def seedStep304 : SeedData := computeSeed% 304 4
private theorem seedStep304_valid : SeedValid 304 4 seedStep304 := by decide +kernel
private def seedStep308 : SeedData := computeSeed% 308 4
private theorem seedStep308_valid : SeedValid 308 4 seedStep308 := by decide +kernel
private def seedStep312 : SeedData := computeSeed% 312 4
private theorem seedStep312_valid : SeedValid 312 4 seedStep312 := by decide +kernel
private def seedStep316 : SeedData := computeSeed% 316 4
private theorem seedStep316_valid : SeedValid 316 4 seedStep316 := by decide +kernel
private def seedStep320 : SeedData := computeSeed% 320 4
private theorem seedStep320_valid : SeedValid 320 4 seedStep320 := by decide +kernel
private def seedStep324 : SeedData := computeSeed% 324 4
private theorem seedStep324_valid : SeedValid 324 4 seedStep324 := by decide +kernel
private def seedStep328 : SeedData := computeSeed% 328 4
private theorem seedStep328_valid : SeedValid 328 4 seedStep328 := by decide +kernel
private def seedStep332 : SeedData := computeSeed% 332 4
private theorem seedStep332_valid : SeedValid 332 4 seedStep332 := by decide +kernel

def seedPair5 : SeedData :=
  seedStep280 +
  seedStep284 +
  seedStep288 +
  seedStep292 +
  seedStep296 +
  seedStep300 +
  seedStep304 +
  seedStep308 +
  seedStep312 +
  seedStep316 +
  seedStep320 +
  seedStep324 +
  seedStep328 +
  seedStep332

theorem seedPanel5 : SeedValid 280 56 seedPair5 :=
  (((((((((((((seedStep280_valid.join
    seedStep284_valid).join
    seedStep288_valid).join
    seedStep292_valid).join
    seedStep296_valid).join
    seedStep300_valid).join
    seedStep304_valid).join
    seedStep308_valid).join
    seedStep312_valid).join
    seedStep316_valid).join
    seedStep320_valid).join
    seedStep324_valid).join
    seedStep328_valid).join
    seedStep332_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

