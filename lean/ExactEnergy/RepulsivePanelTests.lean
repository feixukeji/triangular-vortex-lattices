import ExactEnergy.RepulsiveFastRows
import ExactCertificates.TaylorProfiles

/-!
# Finite Taylor checks for all ten parameter families
-/

section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical
namespace Vortex.Repulsive
namespace Rows
open Elimination SQC Bounds
variable {z σ d a t : ℝ}

open Compact
namespace Packing

def scalarPanels (k : Profile) : Prop :=
  ∀ i : Panel, Fast.tableScalar k (rows k plusBall plusBall minusBall false) i

def pairPanels (k : Profile) (D A : RB) : Prop :=
  ∀ i : Panel, Fast.tablePair k D A (rows k D A minusBall false) (rows k D A plusBall true) i

def smallPanels (n : ℤ) : Prop :=
  let D := RB.ofInt n
  pairPanels .upper D (upperB D) ∧ pairPanels .lower D (lowerB D)

def edgePanels (U : RB) : Prop :=
  ∀ i : Panel, Fast.tableEdge U (edge U false) (edge U true) i

structure PanelTests : Prop where
  minus : scalarPanels .minus
  plus : scalarPanels .plus
  three : smallPanels 3
  four : smallPanels 4
  seven : smallPanels 7
  left : edgePanels RB.zero
  right : edgePanels (RB.ofFrac 1 30)

end Packing

end Rows
end Vortex.Repulsive
end
