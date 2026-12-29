import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 3. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep168 : SeedData := computeSeed% 168 4
private theorem seedStep168_valid : SeedValid 168 4 seedStep168 := by decide +kernel
private def seedStep172 : SeedData := computeSeed% 172 4
private theorem seedStep172_valid : SeedValid 172 4 seedStep172 := by decide +kernel
private def seedStep176 : SeedData := computeSeed% 176 4
private theorem seedStep176_valid : SeedValid 176 4 seedStep176 := by decide +kernel
private def seedStep180 : SeedData := computeSeed% 180 4
private theorem seedStep180_valid : SeedValid 180 4 seedStep180 := by decide +kernel
private def seedStep184 : SeedData := computeSeed% 184 4
private theorem seedStep184_valid : SeedValid 184 4 seedStep184 := by decide +kernel
private def seedStep188 : SeedData := computeSeed% 188 4
private theorem seedStep188_valid : SeedValid 188 4 seedStep188 := by decide +kernel
private def seedStep192 : SeedData := computeSeed% 192 4
private theorem seedStep192_valid : SeedValid 192 4 seedStep192 := by decide +kernel
private def seedStep196 : SeedData := computeSeed% 196 4
private theorem seedStep196_valid : SeedValid 196 4 seedStep196 := by decide +kernel
private def seedStep200 : SeedData := computeSeed% 200 4
private theorem seedStep200_valid : SeedValid 200 4 seedStep200 := by decide +kernel
private def seedStep204 : SeedData := computeSeed% 204 4
private theorem seedStep204_valid : SeedValid 204 4 seedStep204 := by decide +kernel
private def seedStep208 : SeedData := computeSeed% 208 4
private theorem seedStep208_valid : SeedValid 208 4 seedStep208 := by decide +kernel
private def seedStep212 : SeedData := computeSeed% 212 4
private theorem seedStep212_valid : SeedValid 212 4 seedStep212 := by decide +kernel
private def seedStep216 : SeedData := computeSeed% 216 4
private theorem seedStep216_valid : SeedValid 216 4 seedStep216 := by decide +kernel
private def seedStep220 : SeedData := computeSeed% 220 4
private theorem seedStep220_valid : SeedValid 220 4 seedStep220 := by decide +kernel

def seedPair3 : SeedData :=
  seedStep168 +
  seedStep172 +
  seedStep176 +
  seedStep180 +
  seedStep184 +
  seedStep188 +
  seedStep192 +
  seedStep196 +
  seedStep200 +
  seedStep204 +
  seedStep208 +
  seedStep212 +
  seedStep216 +
  seedStep220

theorem seedPanel3 : SeedValid 168 56 seedPair3 :=
  (((((((((((((seedStep168_valid.join
    seedStep172_valid).join
    seedStep176_valid).join
    seedStep180_valid).join
    seedStep184_valid).join
    seedStep188_valid).join
    seedStep192_valid).join
    seedStep196_valid).join
    seedStep200_valid).join
    seedStep204_valid).join
    seedStep208_valid).join
    seedStep212_valid).join
    seedStep216_valid).join
    seedStep220_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

