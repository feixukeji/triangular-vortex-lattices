import ExactCertificates.TaylorPackets
import ExactCertificates.TaylorProfiles
import ExactCertificates.TaylorShared

/-!
# Substitution of checked Taylor products into each sign test

The six blocks have literal indices. This makes the three large integer
products in each block identical expressions at each requested entry.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Vortex.Repulsive
namespace Compact.Fast.Packets
set_option maxRecDepth 6000
set_option maxHeartbeats 460000

def chooseJets (p : Packet) (Q : Batch) (j d : ℕ) : RB :=
  if d < 20 then recoverAt p (Q 0) (j%54) (d%20)
  else if d < 40 then recoverAt p (Q 1) (j%54) (d%20)
  else recoverAt p (Q 2) (j%54) (d%20)

def result (P Q : Batch) (T : Solutions) (s : ℤ) (i : Panel) (j d : ℕ) : RB :=
  if j < 108 ∧ d < 54 then
    if j < 54 then chooseJets (P 0) Q j d else chooseJets (P 1) Q j d
  else synthesize basis T s i j d

variable {P Q R S : Batch} {T V : Solutions} {s : ℤ} {i : Panel}

theorem result_eq (hp : ValidRows P T) (hq : ValidJets Q basis s i) :
    result P Q T s i = synthesize basis T s i := by
  funext j d
  unfold result
  split
  next h =>
    rw [← packed_eq hp hq h.1 h.2]
    unfold packed chooseJets
    have hj : j/54 = if j < 54 then 0 else 1 := by split <;> omega
    have hd : d/20 = if d < 20 then 0 else if d < 40 then 1 else 2 := by split_ifs <;> omega
    simp only [hj,hd]
    split_ifs <;> rfl
  rfl

def scalar (k : Profile) (M : ℕ → Rows.Candidate) (P Q : Batch) (i : Panel) : Bool :=
  Shared.target k (targetB k (RB.ofInt 1) (RB.ofInt 1))
    (result P Q (ofTable M) (-1) i) i

theorem scalar_eq {k : Profile} {M : ℕ → Rows.Candidate} (hp : ValidRows P (ofTable M))
    (hq : ValidJets Q basis (-1) i) : scalar k M P Q i = tableScalar k M i := by
  simp only [scalar,Shared.target_eq,tableScalar,Fast.scalar,checkTarget,assembled,qBoxes,
    result_eq hp hq]

def paired (P Q R S : Batch) (T V : Solutions) (s : ℤ) (i : Panel) (j : ℕ) : Boxes :=
  halfBoxes (RB.ofInt s) (result P Q T (-1) i j) (result R S V 1 i j)

theorem paired_eq (hp : ValidRows P T) (hq : ValidJets Q basis (-1) i)
    (hr : ValidRows R V) (hs : ValidJets S basis 1 i) (s : ℤ) :
    paired P Q R S T V s i = Fast.paired T V s i := by
  funext j
  simp only [paired,Fast.paired,result_eq hp hq,result_eq hr hs]

def pair (k : Profile) (D A : RB) (M N : ℕ → Rows.Candidate) (P Q R S : Batch)
    (i : Panel) : Bool :=
  let B := targetB k D A
  let f := paired P Q R S (ofTable M) (ofTable N)
  Shared.target k B (f 1 i) i && Shared.dual k B (f (-1) i) i

theorem pair_eq {k : Profile} {D A : RB} {M N : ℕ → Rows.Candidate}
    (hp : ValidRows P (ofTable M)) (hq : ValidJets Q basis (-1) i)
    (hr : ValidRows R (ofTable N)) (hs : ValidJets S basis 1 i) :
    pair k D A M N P Q R S i = tablePair k D A M N i := by
  simp only [pair,Shared.target_eq,Shared.dual_eq,tablePair,Fast.pair,checkTarget,assembled,
    qBoxes,paired_eq hp hq hr hs]

def edge (U : RB) (m p : Rows.Candidate) (P Q R S : Batch) (i : Panel) : Bool :=
  let f := paired P Q R S (singleton minusFreeB m.X) (singleton plusFreeB p.X)
  let test := fun (q : Piece) => q.verify i U (f 1 i 0)
  test .initial && test .quadratic && test .zero && test .negative &&
    test .beyond && Piece.dual.verify i U (f (-1) i 0)

theorem edge_eq {U : RB} {m p : Rows.Candidate}
    (hp : ValidRows P (singleton minusFreeB m.X)) (hq : ValidJets Q basis (-1) i)
    (hr : ValidRows R (singleton plusFreeB p.X)) (hs : ValidJets S basis 1 i) :
    edge U m p P Q R S i = tableEdge U m p i := by
  simp only [edge,tableEdge,Fast.edge,Fast.edgeBoxes,paired_eq hp hq hr hs]

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
