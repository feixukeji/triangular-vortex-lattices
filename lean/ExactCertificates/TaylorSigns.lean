import ExactCertificates.TaylorSolutions

/-!
# Assembling all compact inequalities at one Taylor center
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Vortex.Repulsive Vortex.Repulsive.Rows
namespace Compact.Fast.Packets
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000
set_option Elab.async false

structure Signs (i : Panel) : Prop where
  minus1 : Fast.tableScalar .minus (signedRows .minus plusBall plusBall false) i
  plus1 : Fast.tableScalar .plus (signedRows .plus plusBall plusBall false) i
  upper3 : Fast.tablePair .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) false) (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) true) i
  lower3 : Fast.tablePair .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) (signedRows .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) false) (signedRows .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) true) i
  upper4 : Fast.tablePair .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) false) (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) true) i
  lower4 : Fast.tablePair .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) false) (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) true) i
  upper7 : Fast.tablePair .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) false) (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) true) i
  lower7 : Fast.tablePair .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) false) (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) true) i
  edge0 : Fast.tableEdge RB.zero (Packing.edge RB.zero false) (Packing.edge RB.zero true) i
  edge1 : Fast.tableEdge (RB.ofFrac 1 30) (Packing.edge (RB.ofFrac 1 30) false) (Packing.edge (RB.ofFrac 1 30) true) i

structure Tests (i : Panel) (Y Z : Batch) : Prop where
  minus1 : scalar .minus (signedRows .minus plusBall plusBall false) minus1M Y i
  plus1 : scalar .plus (signedRows .plus plusBall plusBall false) plus1M Y i
  upper3 : pair .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) false) (signedRows .upper (RB.ofInt 3) (upperB (RB.ofInt 3)) true) upper3M Y upper3P Z i
  lower3 : pair .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) (signedRows .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) false) (signedRows .lower (RB.ofInt 3) (lowerB (RB.ofInt 3)) true) lower3M Y lower3P Z i
  upper4 : pair .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) false) (signedRows .upper (RB.ofInt 4) (upperB (RB.ofInt 4)) true) upper4M Y upper4P Z i
  lower4 : pair .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) false) (signedRows .lower (RB.ofInt 4) (lowerB (RB.ofInt 4)) true) lower4M Y lower4P Z i
  upper7 : pair .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) false) (signedRows .upper (RB.ofInt 7) (upperB (RB.ofInt 7)) true) upper7M Y upper7P Z i
  lower7 : pair .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) false) (signedRows .lower (RB.ofInt 7) (lowerB (RB.ofInt 7)) true) lower7M Y lower7P Z i
  edge0 : edge RB.zero (Packing.edge RB.zero false) (Packing.edge RB.zero true) edge0M Y edge0P Z i
  edge1 : edge (RB.ofFrac 1 30) (Packing.edge (RB.ofFrac 1 30) false) (Packing.edge (RB.ofFrac 1 30) true) edge1M Y edge1P Z i

theorem Tests.signs {i : Panel} {Y Z : Batch} (hy : ValidJets Y basis (-1) i)
    (hz : ValidJets Z basis 1 i) (h : Tests i Y Z) : Signs i := by
  constructor
  · rw [← scalar_eq minus1M_valid hy]
    exact h.minus1
  · rw [← scalar_eq plus1M_valid hy]
    exact h.plus1
  · rw [← pair_eq upper3M_valid hy upper3P_valid hz]
    exact h.upper3
  · rw [← pair_eq lower3M_valid hy lower3P_valid hz]
    exact h.lower3
  · rw [← pair_eq upper4M_valid hy upper4P_valid hz]
    exact h.upper4
  · rw [← pair_eq lower4M_valid hy lower4P_valid hz]
    exact h.lower4
  · rw [← pair_eq upper7M_valid hy upper7P_valid hz]
    exact h.upper7
  · rw [← pair_eq lower7M_valid hy lower7P_valid hz]
    exact h.lower7
  · rw [← edge_eq edge0M_valid hy edge0P_valid hz]
    exact h.edge0
  · rw [← edge_eq edge1M_valid hy edge1P_valid hz]
    exact h.edge1

theorem panelTests (h : ∀ i : Panel, Signs i) : Packing.PanelTests :=
  ⟨fun i => (h i).minus1,fun i => (h i).plus1,
    ⟨fun i => (h i).upper3,fun i => (h i).lower3⟩,
    ⟨fun i => (h i).upper4,fun i => (h i).lower4⟩,
    ⟨fun i => (h i).upper7,fun i => (h i).lower7⟩,
    fun i => (h i).edge0,fun i => (h i).edge1⟩

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
