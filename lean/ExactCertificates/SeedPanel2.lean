import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 2. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep112 : SeedData := computeSeed% 112 4
private theorem seedStep112_valid : SeedValid 112 4 seedStep112 := by decide +kernel
private def seedStep116 : SeedData := computeSeed% 116 4
private theorem seedStep116_valid : SeedValid 116 4 seedStep116 := by decide +kernel
private def seedStep120 : SeedData := computeSeed% 120 4
private theorem seedStep120_valid : SeedValid 120 4 seedStep120 := by decide +kernel
private def seedStep124 : SeedData := computeSeed% 124 4
private theorem seedStep124_valid : SeedValid 124 4 seedStep124 := by decide +kernel
private def seedStep128 : SeedData := computeSeed% 128 4
private theorem seedStep128_valid : SeedValid 128 4 seedStep128 := by decide +kernel
private def seedStep132 : SeedData := computeSeed% 132 4
private theorem seedStep132_valid : SeedValid 132 4 seedStep132 := by decide +kernel
private def seedStep136 : SeedData := computeSeed% 136 4
private theorem seedStep136_valid : SeedValid 136 4 seedStep136 := by decide +kernel
private def seedStep140 : SeedData := computeSeed% 140 4
private theorem seedStep140_valid : SeedValid 140 4 seedStep140 := by decide +kernel
private def seedStep144 : SeedData := computeSeed% 144 4
private theorem seedStep144_valid : SeedValid 144 4 seedStep144 := by decide +kernel
private def seedStep148 : SeedData := computeSeed% 148 4
private theorem seedStep148_valid : SeedValid 148 4 seedStep148 := by decide +kernel
private def seedStep152 : SeedData := computeSeed% 152 4
private theorem seedStep152_valid : SeedValid 152 4 seedStep152 := by decide +kernel
private def seedStep156 : SeedData := computeSeed% 156 4
private theorem seedStep156_valid : SeedValid 156 4 seedStep156 := by decide +kernel
private def seedStep160 : SeedData := computeSeed% 160 4
private theorem seedStep160_valid : SeedValid 160 4 seedStep160 := by decide +kernel
private def seedStep164 : SeedData := computeSeed% 164 4
private theorem seedStep164_valid : SeedValid 164 4 seedStep164 := by decide +kernel

def seedPair2 : SeedData :=
  seedStep112 +
  seedStep116 +
  seedStep120 +
  seedStep124 +
  seedStep128 +
  seedStep132 +
  seedStep136 +
  seedStep140 +
  seedStep144 +
  seedStep148 +
  seedStep152 +
  seedStep156 +
  seedStep160 +
  seedStep164

theorem seedPanel2 : SeedValid 112 56 seedPair2 :=
  (((((((((((((seedStep112_valid.join
    seedStep116_valid).join
    seedStep120_valid).join
    seedStep124_valid).join
    seedStep128_valid).join
    seedStep132_valid).join
    seedStep136_valid).join
    seedStep140_valid).join
    seedStep144_valid).join
    seedStep148_valid).join
    seedStep152_valid).join
    seedStep156_valid).join
    seedStep160_valid).join
    seedStep164_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

