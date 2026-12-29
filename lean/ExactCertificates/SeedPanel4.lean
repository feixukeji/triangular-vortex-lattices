import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 4. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep224 : SeedData := computeSeed% 224 4
private theorem seedStep224_valid : SeedValid 224 4 seedStep224 := by decide +kernel
private def seedStep228 : SeedData := computeSeed% 228 4
private theorem seedStep228_valid : SeedValid 228 4 seedStep228 := by decide +kernel
private def seedStep232 : SeedData := computeSeed% 232 4
private theorem seedStep232_valid : SeedValid 232 4 seedStep232 := by decide +kernel
private def seedStep236 : SeedData := computeSeed% 236 4
private theorem seedStep236_valid : SeedValid 236 4 seedStep236 := by decide +kernel
private def seedStep240 : SeedData := computeSeed% 240 4
private theorem seedStep240_valid : SeedValid 240 4 seedStep240 := by decide +kernel
private def seedStep244 : SeedData := computeSeed% 244 4
private theorem seedStep244_valid : SeedValid 244 4 seedStep244 := by decide +kernel
private def seedStep248 : SeedData := computeSeed% 248 4
private theorem seedStep248_valid : SeedValid 248 4 seedStep248 := by decide +kernel
private def seedStep252 : SeedData := computeSeed% 252 4
private theorem seedStep252_valid : SeedValid 252 4 seedStep252 := by decide +kernel
private def seedStep256 : SeedData := computeSeed% 256 4
private theorem seedStep256_valid : SeedValid 256 4 seedStep256 := by decide +kernel
private def seedStep260 : SeedData := computeSeed% 260 4
private theorem seedStep260_valid : SeedValid 260 4 seedStep260 := by decide +kernel
private def seedStep264 : SeedData := computeSeed% 264 4
private theorem seedStep264_valid : SeedValid 264 4 seedStep264 := by decide +kernel
private def seedStep268 : SeedData := computeSeed% 268 4
private theorem seedStep268_valid : SeedValid 268 4 seedStep268 := by decide +kernel
private def seedStep272 : SeedData := computeSeed% 272 4
private theorem seedStep272_valid : SeedValid 272 4 seedStep272 := by decide +kernel
private def seedStep276 : SeedData := computeSeed% 276 4
private theorem seedStep276_valid : SeedValid 276 4 seedStep276 := by decide +kernel

def seedPair4 : SeedData :=
  seedStep224 +
  seedStep228 +
  seedStep232 +
  seedStep236 +
  seedStep240 +
  seedStep244 +
  seedStep248 +
  seedStep252 +
  seedStep256 +
  seedStep260 +
  seedStep264 +
  seedStep268 +
  seedStep272 +
  seedStep276

theorem seedPanel4 : SeedValid 224 56 seedPair4 :=
  (((((((((((((seedStep224_valid.join
    seedStep228_valid).join
    seedStep232_valid).join
    seedStep236_valid).join
    seedStep240_valid).join
    seedStep244_valid).join
    seedStep248_valid).join
    seedStep252_valid).join
    seedStep256_valid).join
    seedStep260_valid).join
    seedStep264_valid).join
    seedStep268_valid).join
    seedStep272_valid).join
    seedStep276_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

