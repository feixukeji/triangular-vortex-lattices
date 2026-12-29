import ExactEnergy.RepulsiveFastRows

/-!
# The complete list of trial-solution checks

The two endpoint problems require one signed pair each. Each of the six
small-cell families requires a pair for every coefficient. The two
scalar families need only their negative-sign solutions.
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

def scalarRow (k : Profile) (i : ℕ) : Bool :=
  let m := rows k plusBall plusBall minusBall false i
  m.check && m.bracket.check

def pairRow (k : Profile) (D A : RB) (i : ℕ) : Bool :=
  checkPair (rows k D A minusBall false i) (rows k D A plusBall true i)

def smallRows (n : ℤ) : Prop :=
  let D := RB.ofInt n
  allRows .upper (pairRow .upper D (upperB D)) ∧ allRows .lower (pairRow .lower D (lowerB D))

def edgeRow (U : RB) := checkPair (edge U false) (edge U true)

structure RowTests : Prop where
  minus : allRows .minus (scalarRow .minus)
  plus : allRows .plus (scalarRow .plus)
  three : smallRows 3
  four : smallRows 4
  seven : smallRows 7
  left : edgeRow RB.zero
  right : edgeRow (RB.ofFrac 1 30)

end Packing

end Rows
end Vortex.Repulsive
end
