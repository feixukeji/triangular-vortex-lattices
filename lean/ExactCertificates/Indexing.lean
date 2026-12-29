import ExactCertificates.EntryBalls

namespace TriangularVortexLattices.ExactCertificates.Bounds
open BlockData Interpolation
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000

def listedNode (i : ℕ) : ℤ :=
  [1,3,4,7,9,12,13,16,19,21,25,27,28,31,36,37,39,40,43,45,48,49,52,
   55,57,61,63,64,67,72,73,75,76,79,81,84,85][i/2]?.getD 0

def listedSlope (i : ℕ) : Bool := i%2 == 1

def listedGood (i j : ℕ) (plus : Bool) :=
  within (entryB plus (listedNode i) (listedNode j) (listedSlope i) (listedSlope j))
    (val (centralRows plus) i j) (10^16)

instance (i j : ℕ) (plus : Bool) : Decidable (listedGood i j plus) := by
  unfold listedGood; infer_instance

def goodCore (k : ℕ) := ∀ i : Fin 2, ∀ j : Fin 20, ∀ plus, listedGood (2*k+i.val) j plus

instance (k : ℕ) : Decidable (goodCore k) := by unfold goodCore; infer_instance

private lemma listedCorrect : ∀ k : Fin 74,
    ((serial.symm k).1.val = listedNode k.val ∧ (serial.symm k).2 = listedSlope k.val) := by
  let f : Fin 37 → ℤ := fun k => listedNode (2*k.val)
  have h : f = ⇑(finiteNodes.orderEmbOfFin finiteNodes_check.1) := by
    apply Finset.orderEmbOfFin_unique
    · unfold f
      decide +kernel
    · change ∀ ⦃i j : Fin 37⦄, i < j → listedNode (2*i.val) < listedNode (2*j.val)
      decide +kernel
  have hl : ∀ k : Fin 74, listedNode (2*(k.val / 2)) = listedNode k.val ∧
      finTwoEquiv ((finProdFinEquiv (m := 37) (n := 2)).symm k).2 = listedSlope k.val := by
    decide +kernel
  intro k
  refine ⟨?_,(hl k).2⟩
  change ((finiteNodes.orderIsoOfFin finiteNodes_check.1)
    ((finProdFinEquiv (m := 37) (n := 2)).symm k).1).val = _
  rw [Finset.coe_orderIsoOfFin_apply, ← h]
  exact (hl k).1

theorem serial_correct (i : FinIndex) :
    i.1.val = listedNode (serial i) ∧ i.2 = listedSlope (serial i) := by
  simpa using listedCorrect (serial i)

theorem listed_core_iff : ∀ k : Fin 74, listedNode k.val ∈ coreNodes ↔ k.val < 20 := by
  decide +kernel

end TriangularVortexLattices.ExactCertificates.Bounds

