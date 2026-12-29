import ExactCertificates.TaylorBatch
import ExactEnergy.RepulsiveCandidate

/-!
# Linking certified linear solves to the compact signs

The scalar and bilateral tests use each certified coefficient row at its
serial index. The two limiting cases need a single row for each sign.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Vortex.Repulsive Interpolation
namespace Compact.Fast
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def ofTable (C : ℕ → Rows.Candidate) : Solutions :=
  ⟨fun j => (C j).b,fun j => (C j).X⟩

theorem valid_ofTable {σ : ℝ} {I : FiniteInverse σ} {k : Profile} {d a : ℝ}
    {C : ℕ → Rows.Candidate} (h : Rows.ValidTable C I k d a) :
    (ofTable C).ValidRows I k d a :=
  fun j hj => ⟨(h j hj).free,(h j hj).contains⟩

def tableScalar (k : Profile) (M : ℕ → Rows.Candidate) :=
  scalar (targetB k (RB.ofInt 1) (RB.ofInt 1)) (ofTable M) k

def tablePair (k : Profile) (D A : RB) (M P : ℕ → Rows.Candidate) :=
  pair (targetB k D A) (ofTable M) (ofTable P) k

def tableEdge (U : RB) (m p : Rows.Candidate) := edge U m.X p.X

variable {k : Profile} {D A U : RB} {d a u : ℝ}
  {Im : FiniteInverse (-1)} {Ip : FiniteInverse 1}
  {M P : ℕ → Rows.Candidate} {m p : Rows.Candidate}

theorem tableScalar_sound (hb : basis.Valid) (hm : Rows.ValidTable M Im k 1 1)
    (hc : ∀ i, tableScalar k M i) :
    Checked k (Rows.q Im k 1 1) (Rows.r k 1 1) := by
  have h : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1
  exact scalar_sound hb (targetB_valid k le_rfl h h) (valid_ofTable hm) hc

theorem tablePair_sound (hb : basis.Valid) (hd : 1 ≤ d) (hD : D.Mem d) (hA : A.Mem a)
    (hm : Rows.ValidTable M Im k d a) (hp : Rows.ValidTable P Ip k d a)
    (hc : ∀ i, tablePair k D A M P i) :
    Checked k (Rows.bilateralQ Im Ip k d a) (Rows.r k d a) ∧
    Checked k (Rows.dualQ Im Ip k d a) 0 :=
  pair_sound hb (targetB_valid k hd hD hA) (valid_ofTable hm) (valid_ofTable hp) hc

theorem tableEdge_sound (hb : basis.Valid) (hu : U.Mem u)
    (hm : m.Valid (repulsiveFree (-1) 1) (finiteSolution Im (envelope u) (repulsiveFree (-1) 1)))
    (hp : p.Valid (repulsiveFree 1 1) (finiteSolution Ip (envelope u) (repulsiveFree 1 1)))
    (hc : ∀ i, tableEdge U m p i) (σ : ℝ) (hσ : |σ| = 1) :
    CompactBound (half σ (residual Im (envelope u) ((repulsiveFree (-1) 1).wave (-1)))
      (residual Ip (envelope u) ((repulsiveFree 1 1).wave 1))) :=
  edge_sound hb hu hm.contains hp.contains hc σ hσ

end Compact.Fast
end
end TriangularVortexLattices.ExactCertificates
