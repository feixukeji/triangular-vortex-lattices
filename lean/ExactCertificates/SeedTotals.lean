import ExactCertificates.SeedPanel0
import ExactCertificates.SeedPanel1
import ExactCertificates.SeedPanel2
import ExactCertificates.SeedPanel3
import ExactCertificates.SeedPanel4
import ExactCertificates.SeedPanel5
import ExactCertificates.SeedPanel6
import ExactCertificates.SeedPanel7
import ExactCertificates.SeedPanel8
import ExactCertificates.SeedPanel9
import ExactCertificates.SeedPanel10
import ExactCertificates.SeedPanel11
import ExactCertificates.SeedPanel12
import ExactCertificates.SeedPanel13
import ExactCertificates.SeedPanel14
import ExactCertificates.SeedPanel15
import ExactCertificates.SeedPanel16
import ExactCertificates.SeedPanel17
import ExactCertificates.SeedPanel18
import ExactCertificates.SeedPanel19
import ExactCertificates.SeedPanel20
import ExactCertificates.SeedPanel21
import ExactCertificates.SeedPanel22
import ExactCertificates.SeedPanel23
import ExactCertificates.SeedPanel24
import ExactCertificates.SeedPanel25
import ExactCertificates.SeedPanel26
import ExactCertificates.SeedPanel27
import ExactCertificates.SeedPanel28
import ExactCertificates.SeedPanel29

/-! Full packed sums over all 30 frequency panels, with the per-sample bounds. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def seedSum : SeedData :=
  seedPair0 +
  seedPair1 +
  seedPair2 +
  seedPair3 +
  seedPair4 +
  seedPair5 +
  seedPair6 +
  seedPair7 +
  seedPair8 +
  seedPair9 +
  seedPair10 +
  seedPair11 +
  seedPair12 +
  seedPair13 +
  seedPair14 +
  seedPair15 +
  seedPair16 +
  seedPair17 +
  seedPair18 +
  seedPair19 +
  seedPair20 +
  seedPair21 +
  seedPair22 +
  seedPair23 +
  seedPair24 +
  seedPair25 +
  seedPair26 +
  seedPair27 +
  seedPair28 +
  seedPair29

theorem seedSum_valid : SeedValid 0 1680 seedSum :=
  (((((((((((((((((((((((((((((seedPanel0.join
    seedPanel1).join
    seedPanel2).join
    seedPanel3).join
    seedPanel4).join
    seedPanel5).join
    seedPanel6).join
    seedPanel7).join
    seedPanel8).join
    seedPanel9).join
    seedPanel10).join
    seedPanel11).join
    seedPanel12).join
    seedPanel13).join
    seedPanel14).join
    seedPanel15).join
    seedPanel16).join
    seedPanel17).join
    seedPanel18).join
    seedPanel19).join
    seedPanel20).join
    seedPanel21).join
    seedPanel22).join
    seedPanel23).join
    seedPanel24).join
    seedPanel25).join
    seedPanel26).join
    seedPanel27).join
    seedPanel28).join
    seedPanel29)

end TriangularVortexLattices.ExactCertificates.Bounds

