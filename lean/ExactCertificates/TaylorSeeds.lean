import ExactCertificates.SeedTotals
import ExactCertificates.SeedBridge
import Lean

/-!
# Certified initial values for the radial recurrence

There are 152 rows of values and derivatives at 76 centers, each for
both pole orders at all 27 noncore finite nodes and at zero. The two
zero-pole columns extend through the largest lattice node. All values
and first derivatives are verified against the packed quadrature sums.
-/

namespace TriangularVortexLattices.ExactCertificates.Compact.Radial
open SQC Bounds Pole
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

open Lean Elab Term in
local elab "seedAggregate%" : term => do
  return toExpr ((List.range 12).map seedSum)

private def aggregated : List (ℤ × ℤ) := seedAggregate%
private def packedSeed : SeedData := fun b => aggregated[b]?.getD 0

private theorem block0 : packedSeed 0 = seedSum 0 := by decide +kernel
private theorem block1 : packedSeed 1 = seedSum 1 := by decide +kernel
private theorem block2 : packedSeed 2 = seedSum 2 := by decide +kernel
private theorem block3 : packedSeed 3 = seedSum 3 := by decide +kernel
private theorem block4 : packedSeed 4 = seedSum 4 := by decide +kernel
private theorem block5 : packedSeed 5 = seedSum 5 := by decide +kernel
private theorem block6 : packedSeed 6 = seedSum 6 := by decide +kernel
private theorem block7 : packedSeed 7 = seedSum 7 := by decide +kernel
private theorem block8 : packedSeed 8 = seedSum 8 := by decide +kernel
private theorem block9 : packedSeed 9 = seedSum 9 := by decide +kernel
private theorem block10 : packedSeed 10 = seedSum 10 := by decide +kernel
private theorem block11 : packedSeed 11 = seedSum 11 := by decide +kernel

private theorem packedSeed_valid : SeedValid 0 1680 packedSeed := by
  refine ⟨seedSum_valid.1,fun b => Eq.trans ?_ (seedSum_valid.2 b)⟩
  fin_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11

private def matchedGroup (q : ℕ) : Prop :=
  ∀ i : Fin 8, ∀ j : Fin 54,
    seedMid (8*q+i.val) j.val = (seedBox packedSeed (8*q+i.val) j.val).mid

private instance (q : ℕ) : Decidable (matchedGroup q) := by
  unfold matchedGroup
  infer_instance

private theorem match0 : matchedGroup 0 := by decide +kernel
private theorem match1 : matchedGroup 1 := by decide +kernel
private theorem match2 : matchedGroup 2 := by decide +kernel
private theorem match3 : matchedGroup 3 := by decide +kernel
private theorem match4 : matchedGroup 4 := by decide +kernel
private theorem match5 : matchedGroup 5 := by decide +kernel
private theorem match6 : matchedGroup 6 := by decide +kernel
private theorem match7 : matchedGroup 7 := by decide +kernel
private theorem match8 : matchedGroup 8 := by decide +kernel
private theorem match9 : matchedGroup 9 := by decide +kernel
private theorem match10 : matchedGroup 10 := by decide +kernel
private theorem match11 : matchedGroup 11 := by decide +kernel
private theorem match12 : matchedGroup 12 := by decide +kernel
private theorem match13 : matchedGroup 13 := by decide +kernel
private theorem match14 : matchedGroup 14 := by decide +kernel
private theorem match15 : matchedGroup 15 := by decide +kernel
private theorem match16 : matchedGroup 16 := by decide +kernel
private theorem match17 : matchedGroup 17 := by decide +kernel
private theorem match18 : matchedGroup 18 := by decide +kernel

private theorem matchedGroups (q : Fin 19) : matchedGroup q.val := by
  fin_cases q
  · exact match0
  · exact match1
  · exact match2
  · exact match3
  · exact match4
  · exact match5
  · exact match6
  · exact match7
  · exact match8
  · exact match9
  · exact match10
  · exact match11
  · exact match12
  · exact match13
  · exact match14
  · exact match15
  · exact match16
  · exact match17
  · exact match18

private theorem packedSeed_matched : SeedMatched packedSeed := by
  constructor
  · intro i j
    have h := matchedGroups ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩ j
    simpa only [show 8*(i.val/8)+i.val%8 = i.val by omega] using h
  · decide +kernel

theorem seed_mem (j : Pole.Order) {n : ℤ} (hn : n = 0 ∨ n ∈ finiteNodes ∧ n ∉ coreNodes)
    (i : Panel) {k : ℕ} (hk : k ≤ 1) :
    (seed j n i k).Mem (iteratedDeriv k (poleDual j n) (center i)) :=
  seed_mem_of_checks packedSeed_valid packedSeed_matched j hn i hk

theorem seedZero_mem (j : Pole.Order) {m : ℤ} (hm : m ∈ finiteNodes) {k : ℕ} (hk : k ≤ 1) :
    (seedZero j m k).Mem (iteratedDeriv k (poleDual j 0) m) :=
  seedZero_mem_of_checks packedSeed_valid packedSeed_matched j hm hk

end TriangularVortexLattices.ExactCertificates.Compact.Radial

