import ExactCertificates.SuffixCache
import ExactCertificates.Packed

/-!
# Blockwise checks for the separated factors

A block records the real-real and imaginary-imaginary products. Both
integers are computed as candidate data and compared by kernel reduction.
The checks include all rounding radii and component size bounds.
-/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Packed
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def sampleD (s j : ℕ) : CB :=
  if s < 1680 ∧ j < 54 then storedDensity s j else shiftedDensity s j

theorem sampleD_mem (s j : ℕ) : (sampleD s j).Mem (densityTerm s j) := by
  unfold sampleD
  split
  · rename_i h
    rw [storedDensity_eq _ _ h.1 h.2]
    exact shiftedDensity_mem _ _
  · exact shiftedDensity_mem _ _

def goodSample (s : ℕ) := (∀ i : Fin 20,
    (weightedWave s i.val).nrm < 2^120 ∧ (weightedWave s i.val).rad < 2^9) ∧
    ∀ j : Fin 54,
      (sampleD s j.val).nrm < 2^136 ∧ (sampleD s j.val).rad < 2^32

instance (s : ℕ) : Decidable (goodSample s) := by unfold goodSample; infer_instance

def fR (s i : ℕ) := (weightedWave s i).re
def fI (s i : ℕ) := (weightedWave s i).im
def gR (s j : ℕ) := (sampleD s j).re
def gI (s j : ℕ) := (sampleD s j).im

def contribution (a n : ℕ) : ℤ × ℤ :=
  (packN n (fun k => fR (a+k)) (fun k => gR (a+k)),
   packN n (fun k => fI (a+k)) (fun k => gI (a+k)))

def Valid (a n : ℕ) (p : ℤ × ℤ) : Prop :=
  (∀ s : Fin n, goodSample (a+s.val)) ∧ p = contribution a n

instance (a n : ℕ) (p : ℤ × ℤ) : Decidable (Valid a n p) := by unfold Valid; infer_instance

theorem Valid.join {a n m : ℕ} {p q : ℤ × ℤ} (hp : Valid a n p) (hq : Valid (a+n) m q) :
    Valid a (n+m) (p+q) := by
  constructor
  · intro s
    by_cases h : s.val < n
    · exact hp.1 ⟨s.val,h⟩
    · have hc := hq.1 ⟨s.val - n,by omega⟩
      simpa only [add_assoc,Nat.add_sub_of_le (Nat.le_of_not_lt h)] using hc
  rw [hp.2,hq.2]
  unfold contribution
  rw [packN_add,packN_add n m]
  simp only [add_assoc]
  rfl

end TriangularVortexLattices.ExactCertificates.Bounds


