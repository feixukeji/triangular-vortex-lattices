import ExactCertificates.TaylorZeros
import ExactCertificates.TaylorTarget

/-!
# From a complete table of Taylor tests to the uniform quadratic margin

There are 76 panels and d+2 tests on each panel. At nodes the first
two terms vanish by coefficient uniqueness. At zero the first test may
instead remove one power when the numerator vanishes there.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Set Elimination
namespace Compact

set_option maxRecDepth 3000
set_option maxHeartbeats 900000

def testOrder (i : Panel) := order i + 11

def checkAt (cancel : Bool) (i : Panel) (j : ℕ) (a : Boxes) : Bool :=
  if center8 i = 8 * anchor i then check a 2 (testOrder i - 1) (lo i) (hi i) 31
  else if cancel ∧ i.val = 0 ∧ j = 0 then check a 1 (testOrder i) (lo i) (hi i) 31
  else check a 0 (testOrder i + 1) (lo i) (hi i) 31

def checkPanel (d : ℕ) (cancel : Bool) (i : Panel) (a : ℕ → Boxes) : Bool :=
  allUpto (fun j => checkAt cancel i j (a j)) (d+2)

/-- The finite obligations do not refer to the positive parameter z. -/
def Checked (k : Profile) (q : ℕ → ℝ → ℝ) (r : ℝ → ℝ) : Prop :=
  ∃ (cancel : Bool) (a : Panel → ℕ → Boxes),
    (cancel → r 0 = 0) ∧
    (∀ i j, j < degreeBound k + 2 → ∀ t ∈ Icc (left i) (right i),
      Model (test k (adjusted i q) r j) (center i) t (testOrder i) (a i j)) ∧
    ∀ i, checkPanel (degreeBound k) cancel i (a i)

variable {k : Profile} {q : ℕ → ℝ → ℝ} {r : ℝ → ℝ}

theorem Checked.test_nonneg (h : Checked k q r) {i : Panel}
    (hj : center i = (anchor i:ℝ) → ∀ z, 0 < z →
      mixed k (adjusted i q) r z (center i) = 0 ∧
      HasDerivAt (mixed k (adjusted i q) r z) 0 (center i))
    {t : ℝ} (ht : t ∈ Icc (left i) (right i))
    (j : ℕ) (hj' : j < degreeBound k + 2) : 0 ≤ test k (adjusted i q) r j t := by
  obtain ⟨cancel,a,h₀,hm,hc⟩ := h
  have hd := hm i j hj' t ht
  have hv : checkAt cancel i j (a i j) = true := allUpto_spec (hc i) j hj'
  obtain ⟨hl,hr⟩ := offset ht
  unfold checkAt at hv
  split at hv
  next he =>
    have he' : center i = (anchor i:ℝ) := by rw [center,he]; push_cast; ring
    have hp : 0 < center i := by
      rw [he']
      exact_mod_cast ((mem_finiteNodes _).mp (anchor_mem i)).1.1
    obtain ⟨hz,hz'⟩ := test_double_zero k (adjusted i q) r hp
      (fun l hl => (hm i l hl t ht).1) (hj he') hj'
    exact hd.nonneg_double (by unfold testOrder; omega) hz hz' hl hr hv
  next =>
    split at hv
    next he =>
      obtain ⟨hc,hi,rfl⟩ := he
      have hx : center i = 0 := by simp [center,center8,hi]
      have hz : test k (adjusted i q) r 0 (center i) = 0 := by simp [test,hx,h₀ hc]
      exact hd.nonneg_linear hz (hx.le.trans ((bounds i).1.trans ht.1)) hl hr hv
    next => exact hd.nonneg hl hr hv

theorem Checked.nonneg (h : Checked k q r) {i : Panel}
    (hj : center i = (anchor i:ℝ) → ∀ z, 0 < z →
      mixed k (adjusted i q) r z (center i) = 0 ∧
      HasDerivAt (mixed k (adjusted i q) r z) 0 (center i))
    {z : ℝ} (hz : 0 < z) {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    0 ≤ mixed k (adjusted i q) r z t := by
  have hv := h.test_nonneg hj ht
  apply Elimination.sign k _ ((bounds i).1.trans ht.1) hz
  · exact hv 0 (by omega)
  · intro j hj'
    simpa only [test,hj',ite_true] using hv (j+1) (by omega)
  · simpa only [test,lt_self_iff_false,ite_false] using hv (degreeBound k+1) (by omega)

theorem Checked.bound (h : Checked k q r)
    (hj : ∀ i : Panel, center i = (anchor i:ℝ) → ∀ z, 0 < z →
      mixed k (adjusted i q) r z (center i) = 0 ∧
      HasDerivAt (mixed k (adjusted i q) r z) 0 (center i))
    {z : ℝ} (hz : 0 < z) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 69) :
    1/10^6 * integerDist nodes t ^ 2 ≤ mixed k q r z t := by
  obtain ⟨i,hi⟩ := cover ht hu
  have hv := h.nonneg (hj i) hz hi
  have hsq := pow_le_pow_left₀ (integerDist_nonneg nodes t)
    (integerDist_le ((mem_finiteNodes _).mp (anchor_mem i)).1 t) 2
  rw [sq_abs] at hsq
  rw [mixed] at hv ⊢
  simp only [adjusted,average_sub,average_const k hz.le] at hv
  linarith only [hsq,hv]

end Compact
end
end TriangularVortexLattices.ExactCertificates
