import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 13. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep728 : SeedData := computeSeed% 728 4
private theorem seedStep728_valid : SeedValid 728 4 seedStep728 := by decide +kernel
private def seedStep732 : SeedData := computeSeed% 732 4
private theorem seedStep732_valid : SeedValid 732 4 seedStep732 := by decide +kernel
private def seedStep736 : SeedData := computeSeed% 736 4
private theorem seedStep736_valid : SeedValid 736 4 seedStep736 := by decide +kernel
private def seedStep740 : SeedData := computeSeed% 740 4
private theorem seedStep740_valid : SeedValid 740 4 seedStep740 := by decide +kernel
private def seedStep744 : SeedData := computeSeed% 744 4
private theorem seedStep744_valid : SeedValid 744 4 seedStep744 := by decide +kernel
private def seedStep748 : SeedData := computeSeed% 748 4
private theorem seedStep748_valid : SeedValid 748 4 seedStep748 := by decide +kernel
private def seedStep752 : SeedData := computeSeed% 752 4
private theorem seedStep752_valid : SeedValid 752 4 seedStep752 := by decide +kernel
private def seedStep756 : SeedData := computeSeed% 756 4
private theorem seedStep756_valid : SeedValid 756 4 seedStep756 := by decide +kernel
private def seedStep760 : SeedData := computeSeed% 760 4
private theorem seedStep760_valid : SeedValid 760 4 seedStep760 := by decide +kernel
private def seedStep764 : SeedData := computeSeed% 764 4
private theorem seedStep764_valid : SeedValid 764 4 seedStep764 := by decide +kernel
private def seedStep768 : SeedData := computeSeed% 768 4
private theorem seedStep768_valid : SeedValid 768 4 seedStep768 := by decide +kernel
private def seedStep772 : SeedData := computeSeed% 772 4
private theorem seedStep772_valid : SeedValid 772 4 seedStep772 := by decide +kernel
private def seedStep776 : SeedData := computeSeed% 776 4
private theorem seedStep776_valid : SeedValid 776 4 seedStep776 := by decide +kernel
private def seedStep780 : SeedData := computeSeed% 780 4
private theorem seedStep780_valid : SeedValid 780 4 seedStep780 := by decide +kernel

def seedPair13 : SeedData :=
  seedStep728 +
  seedStep732 +
  seedStep736 +
  seedStep740 +
  seedStep744 +
  seedStep748 +
  seedStep752 +
  seedStep756 +
  seedStep760 +
  seedStep764 +
  seedStep768 +
  seedStep772 +
  seedStep776 +
  seedStep780

theorem seedPanel13 : SeedValid 728 56 seedPair13 :=
  (((((((((((((seedStep728_valid.join
    seedStep732_valid).join
    seedStep736_valid).join
    seedStep740_valid).join
    seedStep744_valid).join
    seedStep748_valid).join
    seedStep752_valid).join
    seedStep756_valid).join
    seedStep760_valid).join
    seedStep764_valid).join
    seedStep768_valid).join
    seedStep772_valid).join
    seedStep776_valid).join
    seedStep780_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

