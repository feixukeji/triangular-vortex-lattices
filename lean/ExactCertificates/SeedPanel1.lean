import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 1. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep56 : SeedData := computeSeed% 56 4
private theorem seedStep56_valid : SeedValid 56 4 seedStep56 := by decide +kernel
private def seedStep60 : SeedData := computeSeed% 60 4
private theorem seedStep60_valid : SeedValid 60 4 seedStep60 := by decide +kernel
private def seedStep64 : SeedData := computeSeed% 64 4
private theorem seedStep64_valid : SeedValid 64 4 seedStep64 := by decide +kernel
private def seedStep68 : SeedData := computeSeed% 68 4
private theorem seedStep68_valid : SeedValid 68 4 seedStep68 := by decide +kernel
private def seedStep72 : SeedData := computeSeed% 72 4
private theorem seedStep72_valid : SeedValid 72 4 seedStep72 := by decide +kernel
private def seedStep76 : SeedData := computeSeed% 76 4
private theorem seedStep76_valid : SeedValid 76 4 seedStep76 := by decide +kernel
private def seedStep80 : SeedData := computeSeed% 80 4
private theorem seedStep80_valid : SeedValid 80 4 seedStep80 := by decide +kernel
private def seedStep84 : SeedData := computeSeed% 84 4
private theorem seedStep84_valid : SeedValid 84 4 seedStep84 := by decide +kernel
private def seedStep88 : SeedData := computeSeed% 88 4
private theorem seedStep88_valid : SeedValid 88 4 seedStep88 := by decide +kernel
private def seedStep92 : SeedData := computeSeed% 92 4
private theorem seedStep92_valid : SeedValid 92 4 seedStep92 := by decide +kernel
private def seedStep96 : SeedData := computeSeed% 96 4
private theorem seedStep96_valid : SeedValid 96 4 seedStep96 := by decide +kernel
private def seedStep100 : SeedData := computeSeed% 100 4
private theorem seedStep100_valid : SeedValid 100 4 seedStep100 := by decide +kernel
private def seedStep104 : SeedData := computeSeed% 104 4
private theorem seedStep104_valid : SeedValid 104 4 seedStep104 := by decide +kernel
private def seedStep108 : SeedData := computeSeed% 108 4
private theorem seedStep108_valid : SeedValid 108 4 seedStep108 := by decide +kernel

def seedPair1 : SeedData :=
  seedStep56 +
  seedStep60 +
  seedStep64 +
  seedStep68 +
  seedStep72 +
  seedStep76 +
  seedStep80 +
  seedStep84 +
  seedStep88 +
  seedStep92 +
  seedStep96 +
  seedStep100 +
  seedStep104 +
  seedStep108

theorem seedPanel1 : SeedValid 56 56 seedPair1 :=
  (((((((((((((seedStep56_valid.join
    seedStep60_valid).join
    seedStep64_valid).join
    seedStep68_valid).join
    seedStep72_valid).join
    seedStep76_valid).join
    seedStep80_valid).join
    seedStep84_valid).join
    seedStep88_valid).join
    seedStep92_valid).join
    seedStep96_valid).join
    seedStep100_valid).join
    seedStep104_valid).join
    seedStep108_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

