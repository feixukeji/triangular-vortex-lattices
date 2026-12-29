import ExactCertificates.SeedProposals
import Lean

/-! Initial radial data from frequency panel 17. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private def seedStep952 : SeedData := computeSeed% 952 4
private theorem seedStep952_valid : SeedValid 952 4 seedStep952 := by decide +kernel
private def seedStep956 : SeedData := computeSeed% 956 4
private theorem seedStep956_valid : SeedValid 956 4 seedStep956 := by decide +kernel
private def seedStep960 : SeedData := computeSeed% 960 4
private theorem seedStep960_valid : SeedValid 960 4 seedStep960 := by decide +kernel
private def seedStep964 : SeedData := computeSeed% 964 4
private theorem seedStep964_valid : SeedValid 964 4 seedStep964 := by decide +kernel
private def seedStep968 : SeedData := computeSeed% 968 4
private theorem seedStep968_valid : SeedValid 968 4 seedStep968 := by decide +kernel
private def seedStep972 : SeedData := computeSeed% 972 4
private theorem seedStep972_valid : SeedValid 972 4 seedStep972 := by decide +kernel
private def seedStep976 : SeedData := computeSeed% 976 4
private theorem seedStep976_valid : SeedValid 976 4 seedStep976 := by decide +kernel
private def seedStep980 : SeedData := computeSeed% 980 4
private theorem seedStep980_valid : SeedValid 980 4 seedStep980 := by decide +kernel
private def seedStep984 : SeedData := computeSeed% 984 4
private theorem seedStep984_valid : SeedValid 984 4 seedStep984 := by decide +kernel
private def seedStep988 : SeedData := computeSeed% 988 4
private theorem seedStep988_valid : SeedValid 988 4 seedStep988 := by decide +kernel
private def seedStep992 : SeedData := computeSeed% 992 4
private theorem seedStep992_valid : SeedValid 992 4 seedStep992 := by decide +kernel
private def seedStep996 : SeedData := computeSeed% 996 4
private theorem seedStep996_valid : SeedValid 996 4 seedStep996 := by decide +kernel
private def seedStep1000 : SeedData := computeSeed% 1000 4
private theorem seedStep1000_valid : SeedValid 1000 4 seedStep1000 := by decide +kernel
private def seedStep1004 : SeedData := computeSeed% 1004 4
private theorem seedStep1004_valid : SeedValid 1004 4 seedStep1004 := by decide +kernel

def seedPair17 : SeedData :=
  seedStep952 +
  seedStep956 +
  seedStep960 +
  seedStep964 +
  seedStep968 +
  seedStep972 +
  seedStep976 +
  seedStep980 +
  seedStep984 +
  seedStep988 +
  seedStep992 +
  seedStep996 +
  seedStep1000 +
  seedStep1004

theorem seedPanel17 : SeedValid 952 56 seedPair17 :=
  (((((((((((((seedStep952_valid.join
    seedStep956_valid).join
    seedStep960_valid).join
    seedStep964_valid).join
    seedStep968_valid).join
    seedStep972_valid).join
    seedStep976_valid).join
    seedStep980_valid).join
    seedStep984_valid).join
    seedStep988_valid).join
    seedStep992_valid).join
    seedStep996_valid).join
    seedStep1000_valid).join
    seedStep1004_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

