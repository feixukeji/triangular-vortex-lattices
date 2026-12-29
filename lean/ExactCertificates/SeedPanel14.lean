import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 14. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep784 : SeedData := computeSeed% 784 4
private theorem seedStep784_valid : SeedValid 784 4 seedStep784 := by decide +kernel
private def seedStep788 : SeedData := computeSeed% 788 4
private theorem seedStep788_valid : SeedValid 788 4 seedStep788 := by decide +kernel
private def seedStep792 : SeedData := computeSeed% 792 4
private theorem seedStep792_valid : SeedValid 792 4 seedStep792 := by decide +kernel
private def seedStep796 : SeedData := computeSeed% 796 4
private theorem seedStep796_valid : SeedValid 796 4 seedStep796 := by decide +kernel
private def seedStep800 : SeedData := computeSeed% 800 4
private theorem seedStep800_valid : SeedValid 800 4 seedStep800 := by decide +kernel
private def seedStep804 : SeedData := computeSeed% 804 4
private theorem seedStep804_valid : SeedValid 804 4 seedStep804 := by decide +kernel
private def seedStep808 : SeedData := computeSeed% 808 4
private theorem seedStep808_valid : SeedValid 808 4 seedStep808 := by decide +kernel
private def seedStep812 : SeedData := computeSeed% 812 4
private theorem seedStep812_valid : SeedValid 812 4 seedStep812 := by decide +kernel
private def seedStep816 : SeedData := computeSeed% 816 4
private theorem seedStep816_valid : SeedValid 816 4 seedStep816 := by decide +kernel
private def seedStep820 : SeedData := computeSeed% 820 4
private theorem seedStep820_valid : SeedValid 820 4 seedStep820 := by decide +kernel
private def seedStep824 : SeedData := computeSeed% 824 4
private theorem seedStep824_valid : SeedValid 824 4 seedStep824 := by decide +kernel
private def seedStep828 : SeedData := computeSeed% 828 4
private theorem seedStep828_valid : SeedValid 828 4 seedStep828 := by decide +kernel
private def seedStep832 : SeedData := computeSeed% 832 4
private theorem seedStep832_valid : SeedValid 832 4 seedStep832 := by decide +kernel
private def seedStep836 : SeedData := computeSeed% 836 4
private theorem seedStep836_valid : SeedValid 836 4 seedStep836 := by decide +kernel

def seedPair14 : SeedData :=
  seedStep784 +
  seedStep788 +
  seedStep792 +
  seedStep796 +
  seedStep800 +
  seedStep804 +
  seedStep808 +
  seedStep812 +
  seedStep816 +
  seedStep820 +
  seedStep824 +
  seedStep828 +
  seedStep832 +
  seedStep836

theorem seedPanel14 : SeedValid 784 56 seedPair14 :=
  (((((((((((((seedStep784_valid.join
    seedStep788_valid).join
    seedStep792_valid).join
    seedStep796_valid).join
    seedStep800_valid).join
    seedStep804_valid).join
    seedStep808_valid).join
    seedStep812_valid).join
    seedStep816_valid).join
    seedStep820_valid).join
    seedStep824_valid).join
    seedStep828_valid).join
    seedStep832_valid).join
    seedStep836_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

