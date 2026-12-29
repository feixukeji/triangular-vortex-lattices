import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 12. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep672 : SeedData := computeSeed% 672 4
private theorem seedStep672_valid : SeedValid 672 4 seedStep672 := by decide +kernel
private def seedStep676 : SeedData := computeSeed% 676 4
private theorem seedStep676_valid : SeedValid 676 4 seedStep676 := by decide +kernel
private def seedStep680 : SeedData := computeSeed% 680 4
private theorem seedStep680_valid : SeedValid 680 4 seedStep680 := by decide +kernel
private def seedStep684 : SeedData := computeSeed% 684 4
private theorem seedStep684_valid : SeedValid 684 4 seedStep684 := by decide +kernel
private def seedStep688 : SeedData := computeSeed% 688 4
private theorem seedStep688_valid : SeedValid 688 4 seedStep688 := by decide +kernel
private def seedStep692 : SeedData := computeSeed% 692 4
private theorem seedStep692_valid : SeedValid 692 4 seedStep692 := by decide +kernel
private def seedStep696 : SeedData := computeSeed% 696 4
private theorem seedStep696_valid : SeedValid 696 4 seedStep696 := by decide +kernel
private def seedStep700 : SeedData := computeSeed% 700 4
private theorem seedStep700_valid : SeedValid 700 4 seedStep700 := by decide +kernel
private def seedStep704 : SeedData := computeSeed% 704 4
private theorem seedStep704_valid : SeedValid 704 4 seedStep704 := by decide +kernel
private def seedStep708 : SeedData := computeSeed% 708 4
private theorem seedStep708_valid : SeedValid 708 4 seedStep708 := by decide +kernel
private def seedStep712 : SeedData := computeSeed% 712 4
private theorem seedStep712_valid : SeedValid 712 4 seedStep712 := by decide +kernel
private def seedStep716 : SeedData := computeSeed% 716 4
private theorem seedStep716_valid : SeedValid 716 4 seedStep716 := by decide +kernel
private def seedStep720 : SeedData := computeSeed% 720 4
private theorem seedStep720_valid : SeedValid 720 4 seedStep720 := by decide +kernel
private def seedStep724 : SeedData := computeSeed% 724 4
private theorem seedStep724_valid : SeedValid 724 4 seedStep724 := by decide +kernel

def seedPair12 : SeedData :=
  seedStep672 +
  seedStep676 +
  seedStep680 +
  seedStep684 +
  seedStep688 +
  seedStep692 +
  seedStep696 +
  seedStep700 +
  seedStep704 +
  seedStep708 +
  seedStep712 +
  seedStep716 +
  seedStep720 +
  seedStep724

theorem seedPanel12 : SeedValid 672 56 seedPair12 :=
  (((((((((((((seedStep672_valid.join
    seedStep676_valid).join
    seedStep680_valid).join
    seedStep684_valid).join
    seedStep688_valid).join
    seedStep692_valid).join
    seedStep696_valid).join
    seedStep700_valid).join
    seedStep704_valid).join
    seedStep708_valid).join
    seedStep712_valid).join
    seedStep716_valid).join
    seedStep720_valid).join
    seedStep724_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

