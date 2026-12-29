import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 0. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep0 : SeedData := computeSeed% 0 4
private theorem seedStep0_valid : SeedValid 0 4 seedStep0 := by decide +kernel
private def seedStep4 : SeedData := computeSeed% 4 4
private theorem seedStep4_valid : SeedValid 4 4 seedStep4 := by decide +kernel
private def seedStep8 : SeedData := computeSeed% 8 4
private theorem seedStep8_valid : SeedValid 8 4 seedStep8 := by decide +kernel
private def seedStep12 : SeedData := computeSeed% 12 4
private theorem seedStep12_valid : SeedValid 12 4 seedStep12 := by decide +kernel
private def seedStep16 : SeedData := computeSeed% 16 4
private theorem seedStep16_valid : SeedValid 16 4 seedStep16 := by decide +kernel
private def seedStep20 : SeedData := computeSeed% 20 4
private theorem seedStep20_valid : SeedValid 20 4 seedStep20 := by decide +kernel
private def seedStep24 : SeedData := computeSeed% 24 4
private theorem seedStep24_valid : SeedValid 24 4 seedStep24 := by decide +kernel
private def seedStep28 : SeedData := computeSeed% 28 4
private theorem seedStep28_valid : SeedValid 28 4 seedStep28 := by decide +kernel
private def seedStep32 : SeedData := computeSeed% 32 4
private theorem seedStep32_valid : SeedValid 32 4 seedStep32 := by decide +kernel
private def seedStep36 : SeedData := computeSeed% 36 4
private theorem seedStep36_valid : SeedValid 36 4 seedStep36 := by decide +kernel
private def seedStep40 : SeedData := computeSeed% 40 4
private theorem seedStep40_valid : SeedValid 40 4 seedStep40 := by decide +kernel
private def seedStep44 : SeedData := computeSeed% 44 4
private theorem seedStep44_valid : SeedValid 44 4 seedStep44 := by decide +kernel
private def seedStep48 : SeedData := computeSeed% 48 4
private theorem seedStep48_valid : SeedValid 48 4 seedStep48 := by decide +kernel
private def seedStep52 : SeedData := computeSeed% 52 4
private theorem seedStep52_valid : SeedValid 52 4 seedStep52 := by decide +kernel

def seedPair0 : SeedData :=
  seedStep0 +
  seedStep4 +
  seedStep8 +
  seedStep12 +
  seedStep16 +
  seedStep20 +
  seedStep24 +
  seedStep28 +
  seedStep32 +
  seedStep36 +
  seedStep40 +
  seedStep44 +
  seedStep48 +
  seedStep52

theorem seedPanel0 : SeedValid 0 56 seedPair0 :=
  (((((((((((((seedStep0_valid.join
    seedStep4_valid).join
    seedStep8_valid).join
    seedStep12_valid).join
    seedStep16_valid).join
    seedStep20_valid).join
    seedStep24_valid).join
    seedStep28_valid).join
    seedStep32_valid).join
    seedStep36_valid).join
    seedStep40_valid).join
    seedStep44_valid).join
    seedStep48_valid).join
    seedStep52_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

