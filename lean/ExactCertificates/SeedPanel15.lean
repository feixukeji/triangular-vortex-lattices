import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 15. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep840 : SeedData := computeSeed% 840 4
private theorem seedStep840_valid : SeedValid 840 4 seedStep840 := by decide +kernel
private def seedStep844 : SeedData := computeSeed% 844 4
private theorem seedStep844_valid : SeedValid 844 4 seedStep844 := by decide +kernel
private def seedStep848 : SeedData := computeSeed% 848 4
private theorem seedStep848_valid : SeedValid 848 4 seedStep848 := by decide +kernel
private def seedStep852 : SeedData := computeSeed% 852 4
private theorem seedStep852_valid : SeedValid 852 4 seedStep852 := by decide +kernel
private def seedStep856 : SeedData := computeSeed% 856 4
private theorem seedStep856_valid : SeedValid 856 4 seedStep856 := by decide +kernel
private def seedStep860 : SeedData := computeSeed% 860 4
private theorem seedStep860_valid : SeedValid 860 4 seedStep860 := by decide +kernel
private def seedStep864 : SeedData := computeSeed% 864 4
private theorem seedStep864_valid : SeedValid 864 4 seedStep864 := by decide +kernel
private def seedStep868 : SeedData := computeSeed% 868 4
private theorem seedStep868_valid : SeedValid 868 4 seedStep868 := by decide +kernel
private def seedStep872 : SeedData := computeSeed% 872 4
private theorem seedStep872_valid : SeedValid 872 4 seedStep872 := by decide +kernel
private def seedStep876 : SeedData := computeSeed% 876 4
private theorem seedStep876_valid : SeedValid 876 4 seedStep876 := by decide +kernel
private def seedStep880 : SeedData := computeSeed% 880 4
private theorem seedStep880_valid : SeedValid 880 4 seedStep880 := by decide +kernel
private def seedStep884 : SeedData := computeSeed% 884 4
private theorem seedStep884_valid : SeedValid 884 4 seedStep884 := by decide +kernel
private def seedStep888 : SeedData := computeSeed% 888 4
private theorem seedStep888_valid : SeedValid 888 4 seedStep888 := by decide +kernel
private def seedStep892 : SeedData := computeSeed% 892 4
private theorem seedStep892_valid : SeedValid 892 4 seedStep892 := by decide +kernel

def seedPair15 : SeedData :=
  seedStep840 +
  seedStep844 +
  seedStep848 +
  seedStep852 +
  seedStep856 +
  seedStep860 +
  seedStep864 +
  seedStep868 +
  seedStep872 +
  seedStep876 +
  seedStep880 +
  seedStep884 +
  seedStep888 +
  seedStep892

theorem seedPanel15 : SeedValid 840 56 seedPair15 :=
  (((((((((((((seedStep840_valid.join
    seedStep844_valid).join
    seedStep848_valid).join
    seedStep852_valid).join
    seedStep856_valid).join
    seedStep860_valid).join
    seedStep864_valid).join
    seedStep868_valid).join
    seedStep872_valid).join
    seedStep876_valid).join
    seedStep880_valid).join
    seedStep884_valid).join
    seedStep888_valid).join
    seedStep892_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

