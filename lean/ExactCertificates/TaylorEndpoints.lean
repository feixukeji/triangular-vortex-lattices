import ExactCertificates.TaylorEnvelope

/-!
# The two large-K endpoint certificates

Once the two solution vectors have been enclosed, the only compact
obligation at an endpoint is the Boolean test on its 76 panels.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Set Vortex.Repulsive Interpolation
namespace Compact

def minusFreeB : FreeBoxes := ⟨RB.ofFrac 3 250,RB.zero,RB.zero,RB.zero⟩
def plusFreeB : FreeBoxes := ⟨RB.zero,RB.ofFrac (-22) 25,RB.zero,RB.zero⟩

theorem minusFree_mem : minusFreeB.Mem (repulsiveFree (-1) 1) := by
  have hb : (RB.ofFrac 3 250).Mem (3/250) := by simpa using RB.mem_ofFrac 3 (q := 250) (by decide)
  norm_num [minusFreeB,FreeBoxes.Mem,repulsiveFree,RB.mem_zero]
  exact hb

theorem plusFree_mem : plusFreeB.Mem (repulsiveFree 1 1) := by
  have hb : (RB.ofFrac (-22) 25).Mem (-22/25) := by simpa using RB.mem_ofFrac (-22) (q := 25) (by decide)
  norm_num [plusFreeB,FreeBoxes.Mem,repulsiveFree,RB.mem_zero] at hb ⊢
  exact hb

def endpointBoxes (M P : FinIndex → RB) (s : ℤ) (i : Panel) :=
  halfBoxes (RB.ofInt s) (signedRowB (RB.ofInt (-1)) minusFreeB M i)
    (signedRowB (RB.ofInt 1) plusFreeB P i)

def checkEndpoint (U : RB) (M P : FinIndex → RB) (i : Panel) : Bool :=
  let checkFirst (p : Piece) := p.verify i U (endpointBoxes M P 1 i)
  checkFirst .initial && checkFirst .quadratic && checkFirst .zero &&
    checkFirst .negative && checkFirst .beyond && Piece.dual.verify i U (endpointBoxes M P (-1) i)

theorem endpoint_bound {U : RB} {u : ℝ} (hu : U.Mem u)
    {Im : FiniteInverse (-1)} {Ip : FiniteInverse 1}
    {M P : FinIndex → RB}
    (hm : ∀ j, (M j).Mem (finiteSolution Im (envelope u) (repulsiveFree (-1) 1) j))
    (hp : ∀ j, (P j).Mem (finiteSolution Ip (envelope u) (repulsiveFree 1 1) j))
    (hc : ∀ i, checkEndpoint U M P i)
    (σ : ℝ) (hσ : |σ| = 1) :
    CompactBound (half σ (residual Im (envelope u) ((repulsiveFree (-1) 1).wave (-1)))
      (residual Ip (envelope u) ((repulsiveFree 1 1).wave 1))) := by
  let m := repulsiveFree (-1) 1
  let p := repulsiveFree 1 1
  let X := approximation Im (envelope u) (m.wave (-1))
  let Y := approximation Ip (envelope u) (p.wave 1)
  have hz (n : ℤ) (hn : n ∈ finiteNodes) := Rows.half_jets Im Ip m p σ (envelope_nodes u) hn
  have hy (s : ℤ) (i : Panel) (t : ℝ) (ht : t ∈ Icc (left i) (right i)) :
      Model (half s X Y) (center i) t (order i) (endpointBoxes M P s i) :=
    half_model (RB.mem_ofInt s)
      (signedRow_model (s := RB.ofInt (-1)) (by simpa using RB.mem_ofInt (-1)) minusFree_mem hm ht)
      (signedRow_model (s := RB.ofInt 1) (by simpa using RB.mem_ofInt 1) plusFree_mem hp ht)
  simp only [checkEndpoint,Bool.and_eq_true] at hc
  simp only [Vortex.Repulsive.residual,half_add] at hz ⊢
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hσ with rfl|rfl
  · have he : half 1 (envelope u) (envelope u) = envelope u := by
      funext t
      rw [half]
      ring
    rw [he]
    simp only [he] at hz
    have hy' := hy 1
    rw [Int.cast_one] at hy'
    refine envelope_direct hu hy' hz ?_
    intro i q hq
    obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,_⟩ := hc i
    cases q
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact absurd rfl hq
  · have he : half (-1) (envelope u) (envelope u) = 0 := by
      funext t
      simp [half]
    rw [he,zero_add]
    simp only [he,zero_add] at hz
    have hy' := hy (-1)
    rw [Int.cast_neg,Int.cast_one] at hy'
    exact envelope_dual hu hy' hz (fun i => (hc i).2)

end Compact
end
end TriangularVortexLattices.ExactCertificates
