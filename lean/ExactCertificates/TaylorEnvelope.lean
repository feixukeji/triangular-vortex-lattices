import ExactCertificates.TaylorPieces
import ExactEnergy.RepulsiveTests

/-!
# Large-K compact tests

Each endpoint in the affine family uses two finite coefficient vectors.
The direct half-sum retains the envelope and checks five pieces. The
half-difference has no target and uses one test per panel.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Set Vortex.Repulsive Interpolation Filter
open scoped Topology
namespace Compact
set_option maxRecDepth 3800
set_option maxHeartbeats 1300000

namespace Piece

def tests (p : Piece) (i : Panel) (U : RB) (Y : Boxes) :=
  addBoxes (addBoxes (p.boxes U i) (pad (order i) Y)) (marginBoxes i)

def verify (p : Piece) (i : Panel) (U : RB) (Y : Boxes) : Bool :=
  let l := p.lBound i
  let r := p.rBound i
  if r < l then true
  else if p.quotient i then
    check (p.tests i U Y) 2 (order i+1) l r 31
  else check (p.tests i U Y) 0 (order i+3) l r 31

theorem bound {p : Piece} {i : Panel} {U : RB} {u : ℝ} (hu : U.Mem u)
    {Y : Boxes} {y : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (left i) (right i))
    (hp : t ∈ Icc ((p.start:ℝ)/200) ((p.stop:ℝ)/200))
    (hy : Model y (center i) t (order i) Y)
    (hz : p.quotient i → (p.term u + y) (center i) = 0 ∧
      HasDerivAt (p.term u + y) 0 (center i))
    (h : p.verify i U Y) : 1/10^6 * integerDist nodes t ^ 2 ≤ p.term u t + y t := by
  let m := fun v : ℝ => -(1/10^6)*(v-anchor i)^2
  have hh : Model (p.term u + y + m) (center i) t (order i+2) (p.tests i U Y) :=
    ((p.model hu i t).add (hy.pad_to (le_trans (by decide) (order_ge i)) 2)).add
      (margin_model i t)
  obtain ⟨hl,hr⟩ := clipped ht hp
  have he : p.lBound i ≤ p.rBound i := by exact_mod_cast hl.trans hr
  have hv : 0 ≤ (p.term u + y + m) t := by
    simp only [verify,not_lt.mpr he,ite_false] at h
    split at h
    next hq =>
      have hx := quotient_center hq
      have hm : HasDerivAt m 0 (center i) := by
        apply ((((hasDerivAt_id' (center i)).sub_const (anchor i : ℝ)).pow 2).const_mul
          (-(1/10^6))).congr_deriv
        simp [hx]
      obtain ⟨hz₀,hz₁⟩ := hz hq
      apply hh.nonneg_double (by omega) _ _ hl hr h
      · rw [Pi.add_apply,hz₀]
        simp [m,hx]
      · exact (hz₁.add hm).deriv.trans (zero_add _)
    next => exact hh.nonneg hl hr h
  have hsq := pow_le_pow_left₀ (integerDist_nonneg nodes t)
    (integerDist_le ((mem_finiteNodes _).mp (anchor_mem i)).1 t) 2
  rw [sq_abs] at hsq
  simp only [Pi.add_apply,m] at hv
  linarith only [hsq,hv]

end Piece

theorem envelope_direct {U : RB} {u : ℝ} (hu : U.Mem u) {Y : Panel → Boxes} {y : ℝ → ℝ}
    (hy : ∀ i t, t ∈ Icc (left i) (right i) → Model y (center i) t (order i) (Y i))
    (hz : ∀ n ∈ finiteNodes, (envelope u + y) n = 0 ∧ HasDerivAt (envelope u + y) 0 n)
    (h : ∀ i (p : Piece), p ≠ .dual → p.verify i U (Y i)) :
    CompactBound (envelope u + y) := by
  intro t ht
  obtain ⟨i,hi⟩ := cover ht.1 ht.2
  obtain ⟨p,hn,hp,he⟩ := Piece.select u ht.1 ht.2
  rw [Pi.add_apply,he]
  refine Piece.bound hu hi hp (hy i t hi) ?_ (h i p hn)
  intro hq
  have eq : envelope u + y =ᶠ[𝓝 (center i)] p.term u + y :=
    (Piece.quotient_valid hq hn u).add (EventuallyEq.rfl)
  have hx := Piece.quotient_center hq
  have hh : (envelope u + y) (center i) = 0 ∧ HasDerivAt (envelope u + y) 0 (center i) := by
    rw [hx]
    exact hz _ (anchor_mem i)
  exact ⟨eq.eq_of_nhds.symm.trans hh.1,hh.2.congr_of_eventuallyEq eq.symm⟩

theorem envelope_dual {U : RB} {u : ℝ} (hu : U.Mem u) {Y : Panel → Boxes} {y : ℝ → ℝ}
    (hy : ∀ i t, t ∈ Icc (left i) (right i) → Model y (center i) t (order i) (Y i))
    (hz : ∀ n ∈ finiteNodes, y n = 0 ∧ HasDerivAt y 0 n)
    (h : ∀ i, Piece.dual.verify i U (Y i)) : CompactBound y := by
  intro t ht
  obtain ⟨i,hi⟩ := cover ht.1 ht.2
  have hp : t ∈ Icc ((Piece.dual.start:ℝ)/200) ((Piece.dual.stop:ℝ)/200) := by
    norm_num [Piece.start,Piece.stop]
    exact ht
  have hz' : Piece.dual.quotient i → (Piece.dual.term u + y) (center i) = 0 ∧
      HasDerivAt (Piece.dual.term u + y) 0 (center i) := by
    intro hq
    rw [show Piece.dual.term u = 0 by rfl,zero_add,Piece.quotient_center hq]
    exact hz _ (anchor_mem i)
  simpa only [Piece.term,zero_add] using Piece.bound hu hi hp (hy i t hi) hz' (h i)

end Compact
end
end TriangularVortexLattices.ExactCertificates
