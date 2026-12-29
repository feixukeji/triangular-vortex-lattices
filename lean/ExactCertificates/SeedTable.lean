import ExactCertificates.SuffixCache
import ExactCertificates.Packed

/-!
# Initial data for the radial differential equation

For the first eight centers the phase step represents one quarter of a
unit. Its fourth power advances the rest of the samples by one unit.
The two additional columns are the double and simple poles at zero.
-/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Packed
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

def seedWave (s i : ℕ) : CB :=
  let r := i/2
  let u := lamB hB (ordinate s)
  let v := rateB u
  let q := cbexp (v.mulRB (RB.ofFrac 1 4))
  let z := if r < 8 then powC q r else powC (powC q 4) (r-6)
  let a := (u.mulRB (wtB (s%56))).mul z
  if i%2 = 1 then a.mul v else a

def seedDensity (s j : ℕ) : CB :=
  if s < 1680 ∧ j < 54 then storedDensity s j else shiftedDensity s j

/-- Eight row blocks cover the 76 Taylor centers. The last four blocks
are transposed to cover the two columns at the zero pole, extending the
sample grid to the largest lattice node at 85. -/
def seedF (b s i : ℕ) : CB :=
  if b < 8 then seedWave s (20*b+i)
  else if i < 2 then seedDensity s (54+i) else CB.zero

def seedG (b s j : ℕ) : CB :=
  if b < 8 then seedDensity s j
  else if 54*(b-8)+j < 184 then seedWave s (54*(b-8)+j) else CB.zero

def seedSized (z : CB) : Prop := z.nrm < 2^136 ∧ z.rad < 2^32

instance (z : CB) : Decidable (seedSized z) := by unfold seedSized; infer_instance

def goodSeed (s : ℕ) : Prop :=
  (∀ i : Fin 184, seedSized (seedWave s i.val)) ∧
  (∀ j : Fin 56, seedSized (seedDensity s j.val))

instance (s : ℕ) : Decidable (goodSeed s) := by unfold goodSeed; infer_instance

abbrev SeedData := ℕ → ℤ × ℤ

def seedPack (a n b : ℕ) : ℤ × ℤ :=
  (packN n (fun s i => (seedF b (a+s) i).re) (fun s j => (seedG b (a+s) j).re),
   packN n (fun s i => (seedF b (a+s) i).im) (fun s j => (seedG b (a+s) j).im))

def SeedValid (a n : ℕ) (p : SeedData) : Prop :=
  (∀ s : Fin n, goodSeed (a+s.val)) ∧ ∀ b : Fin 12, p b.val = seedPack a n b.val

instance (a n : ℕ) (p : SeedData) : Decidable (SeedValid a n p) := by
  unfold SeedValid
  infer_instance

theorem SeedValid.join {a n m : ℕ} {p q : SeedData} (hp : SeedValid a n p)
    (hq : SeedValid (a+n) m q) : SeedValid a (n+m) (p+q) := by
  constructor
  · intro s
    by_cases h : s.val < n
    · exact hp.1 ⟨s.val,h⟩
    · have hc := hq.1 ⟨s.val - n,by omega⟩
      simpa only [add_assoc,Nat.add_sub_of_le (Nat.le_of_not_lt h)] using hc
  intro b
  rw [Pi.add_apply,hp.2 b,hq.2 b]
  unfold seedPack
  rw [packN_add,packN_add n m]
  simp only [add_assoc]
  rfl

end TriangularVortexLattices.ExactCertificates.Bounds

