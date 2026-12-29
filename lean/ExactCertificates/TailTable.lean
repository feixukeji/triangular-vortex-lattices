import ExactCertificates.SuffixCache
import ExactCertificates.Packed

/-!
# Two blocks of large interpolation nodes

The packed sums have twenty rows each. The second block uses only ten
rows, so its remaining entries are zero. The two blocks share the same
density computation at all 448 quadrature points.
-/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Packed
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

abbrev TailData := (ℤ × ℤ) × (ℤ × ℤ)

def tailBase (last : Bool) := if last then 40 else 20

def tailW (last : Bool) (s i : ℕ) : CB :=
  if last ∧ 10 ≤ i then CB.zero else weightedWave (1232+s) (tailBase last + i)

noncomputable def tailX (last : Bool) (s i : ℕ) : ℂ :=
  if last ∧ 10 ≤ i then 0 else waveTerm (1232+s) (tailBase last + i)

theorem tailW_mem (last : Bool) (s i : ℕ) : (tailW last s i).Mem (tailX last s i) := by
  unfold tailW tailX
  split
  · exact CB.mem_zero
  · exact weightedWave_mem _ _

def tailG (s j : ℕ) :=
  if s < 448 ∧ j < 54 then storedDensity (1232+s) j else shiftedDensity (1232+s) j

theorem tailG_mem (s j : ℕ) : (tailG s j).Mem (densityTerm (1232+s) j) := by
  unfold tailG
  split
  · rename_i hs
    rw [storedDensity_eq _ _ (by omega) hs.2]
    exact shiftedDensity_mem _ _
  · exact shiftedDensity_mem _ _

def goodTail (s : ℕ) := (∀ last : Bool, ∀ i : Fin 20,
    (tailW last s i.val).nrm < 2^120 ∧ (tailW last s i.val).rad < 2^9) ∧
    ∀ j : Fin 54, (tailG s j.val).nrm < 2^136 ∧ (tailG s j.val).rad < 2^32

instance (s : ℕ) : Decidable (goodTail s) := by unfold goodTail; infer_instance

def tailBlock (a n : ℕ) (last : Bool) : ℤ × ℤ :=
  (packN n (fun s i => (tailW last (a+s) i).re) (fun s j => (tailG (a+s) j).re),
   packN n (fun s i => (tailW last (a+s) i).im) (fun s j => (tailG (a+s) j).im))

def tailContribution (a n : ℕ) : TailData := (tailBlock a n false, tailBlock a n true)

def TailValid (a n : ℕ) (p : TailData) : Prop :=
  (∀ s : Fin n, goodTail (a+s.val)) ∧ p = tailContribution a n

instance (a n : ℕ) (p : TailData) : Decidable (TailValid a n p) := by
  unfold TailValid
  infer_instance

private theorem tailBlock_add (a n m : ℕ) (last : Bool) :
    tailBlock a n last + tailBlock (a+n) m last = tailBlock a (n+m) last := by
  unfold tailBlock
  rw [packN_add,packN_add n m]
  simp only [add_assoc]
  rfl

theorem TailValid.join {a n m : ℕ} {p q : TailData} (hp : TailValid a n p)
    (hq : TailValid (a+n) m q) : TailValid a (n+m) (p+q) := by
  constructor
  · intro s
    by_cases h : s.val < n
    · exact hp.1 ⟨s.val,h⟩
    · have hc := hq.1 ⟨s.val - n,by omega⟩
      simpa only [add_assoc,Nat.add_sub_of_le (Nat.le_of_not_lt h)] using hc
  rw [hp.2,hq.2]
  exact Prod.ext (tailBlock_add _ _ _ false) (tailBlock_add _ _ _ true)

end TriangularVortexLattices.ExactCertificates.Bounds
