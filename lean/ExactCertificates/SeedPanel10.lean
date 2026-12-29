import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 10. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep560 : SeedData := computeSeed% 560 4
private theorem seedStep560_valid : SeedValid 560 4 seedStep560 := by decide +kernel
private def seedStep564 : SeedData := computeSeed% 564 4
private theorem seedStep564_valid : SeedValid 564 4 seedStep564 := by decide +kernel
private def seedStep568 : SeedData := computeSeed% 568 4
private theorem seedStep568_valid : SeedValid 568 4 seedStep568 := by decide +kernel
private def seedStep572 : SeedData := computeSeed% 572 4
private theorem seedStep572_valid : SeedValid 572 4 seedStep572 := by decide +kernel
private def seedStep576 : SeedData := computeSeed% 576 4
private theorem seedStep576_valid : SeedValid 576 4 seedStep576 := by decide +kernel
private def seedStep580 : SeedData := computeSeed% 580 4
private theorem seedStep580_valid : SeedValid 580 4 seedStep580 := by decide +kernel
private def seedStep584 : SeedData := computeSeed% 584 4
private theorem seedStep584_valid : SeedValid 584 4 seedStep584 := by decide +kernel
private def seedStep588 : SeedData := computeSeed% 588 4
private theorem seedStep588_valid : SeedValid 588 4 seedStep588 := by decide +kernel
private def seedStep592 : SeedData := computeSeed% 592 4
private theorem seedStep592_valid : SeedValid 592 4 seedStep592 := by decide +kernel
private def seedStep596 : SeedData := computeSeed% 596 4
private theorem seedStep596_valid : SeedValid 596 4 seedStep596 := by decide +kernel
private def seedStep600 : SeedData := computeSeed% 600 4
private theorem seedStep600_valid : SeedValid 600 4 seedStep600 := by decide +kernel
private def seedStep604 : SeedData := computeSeed% 604 4
private theorem seedStep604_valid : SeedValid 604 4 seedStep604 := by decide +kernel
private def seedStep608 : SeedData := computeSeed% 608 4
private theorem seedStep608_valid : SeedValid 608 4 seedStep608 := by decide +kernel
private def seedStep612 : SeedData := computeSeed% 612 4
private theorem seedStep612_valid : SeedValid 612 4 seedStep612 := by decide +kernel

def seedPair10 : SeedData :=
  seedStep560 +
  seedStep564 +
  seedStep568 +
  seedStep572 +
  seedStep576 +
  seedStep580 +
  seedStep584 +
  seedStep588 +
  seedStep592 +
  seedStep596 +
  seedStep600 +
  seedStep604 +
  seedStep608 +
  seedStep612

theorem seedPanel10 : SeedValid 560 56 seedPair10 :=
  (((((((((((((seedStep560_valid.join
    seedStep564_valid).join
    seedStep568_valid).join
    seedStep572_valid).join
    seedStep576_valid).join
    seedStep580_valid).join
    seedStep584_valid).join
    seedStep588_valid).join
    seedStep592_valid).join
    seedStep596_valid).join
    seedStep600_valid).join
    seedStep604_valid).join
    seedStep608_valid).join
    seedStep612_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

