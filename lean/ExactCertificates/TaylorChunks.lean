import ExactCertificates.TaylorStrict

/-!
# Grouped verification of scalar and paired profiles
-/
namespace TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Strict
open SQC Vortex.Repulsive Vortex.Repulsive.Rows

def directTests (k : Profile) (D A : RB) (P Q R S : Batch) (i : Panel) : ℕ → Bool :=
  let M := ofTable (signedRows k D A false)
  let N := ofTable (signedRows k D A true)
  tests (cancelFirst k) i (Shared.direct k (targetB k D A) (paired P Q R S M N 1 i) i)

def dualTests (k : Profile) (D A : RB) (P Q R S : Batch) (i : Panel) : ℕ → Bool :=
  let M := ofTable (signedRows k D A false)
  let N := ofTable (signedRows k D A true)
  tests true i (Shared.transformed k (targetB k D A) (paired P Q R S M N (-1) i) i)

theorem checkPair {k : Profile} {D A : RB} {P Q R S : Batch} {i : Panel}
    (h : allUpto (directTests k D A P Q R S i) (rowCount k + 2))
    (g : allUpto (dualTests k D A P Q R S i) (rowCount k + 2)) :
    pair k D A (signedRows k D A false) (signedRows k D A true) P Q R S i := by
  apply Bool.and_eq_true_iff.mpr
  exact ⟨panel h, panel g⟩

theorem checkScalar {k : Profile} {P Q : Batch} {i : Panel}
    (h : allUpto (tests (cancelFirst k) i (Shared.direct k (targetB k (RB.ofInt 1) (RB.ofInt 1))
      (result P Q (ofTable (signedRows k plusBall plusBall false)) (-1) i) i)) (rowCount k + 2)) :
    scalar k (signedRows k plusBall plusBall false) P Q i :=
  panel h

end TriangularVortexLattices.ExactCertificates.Compact.Fast.Packets.Strict
