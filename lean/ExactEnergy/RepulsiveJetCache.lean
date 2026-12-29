import ExactEnergy.RepulsiveJetTables

/-!
# Kernel validation of the cached finite-node jets

Each equality compares all eight pairs of center and radius at a node.
The serial numbering covers every member of the finite interpolation set.
-/
namespace Vortex.Repulsive.Rows.Packing
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open SQC Bounds

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

private def checkJet (i : ℕ) : Prop :=
  cachedJetRow (listedNode (2*i)) = jetRow (listedNode (2*i))

private instance (i : ℕ) : Decidable (checkJet i) := by unfold checkJet; infer_instance
private theorem validJet0 : checkJet 0 := by decide +kernel
private theorem validJet1 : checkJet 1 := by decide +kernel
private theorem validJet2 : checkJet 2 := by decide +kernel
private theorem validJet3 : checkJet 3 := by decide +kernel
private theorem validJet4 : checkJet 4 := by decide +kernel
private theorem validJet5 : checkJet 5 := by decide +kernel
private theorem validJet6 : checkJet 6 := by decide +kernel
private theorem validJet7 : checkJet 7 := by decide +kernel
private theorem validJet8 : checkJet 8 := by decide +kernel
private theorem validJet9 : checkJet 9 := by decide +kernel
private theorem validJet10 : checkJet 10 := by decide +kernel
private theorem validJet11 : checkJet 11 := by decide +kernel
private theorem validJet12 : checkJet 12 := by decide +kernel
private theorem validJet13 : checkJet 13 := by decide +kernel
private theorem validJet14 : checkJet 14 := by decide +kernel
private theorem validJet15 : checkJet 15 := by decide +kernel
private theorem validJet16 : checkJet 16 := by decide +kernel
private theorem validJet17 : checkJet 17 := by decide +kernel
private theorem validJet18 : checkJet 18 := by decide +kernel
private theorem validJet19 : checkJet 19 := by decide +kernel
private theorem validJet20 : checkJet 20 := by decide +kernel
private theorem validJet21 : checkJet 21 := by decide +kernel
private theorem validJet22 : checkJet 22 := by decide +kernel
private theorem validJet23 : checkJet 23 := by decide +kernel
private theorem validJet24 : checkJet 24 := by decide +kernel
private theorem validJet25 : checkJet 25 := by decide +kernel
private theorem validJet26 : checkJet 26 := by decide +kernel
private theorem validJet27 : checkJet 27 := by decide +kernel
private theorem validJet28 : checkJet 28 := by decide +kernel
private theorem validJet29 : checkJet 29 := by decide +kernel
private theorem validJet30 : checkJet 30 := by decide +kernel
private theorem validJet31 : checkJet 31 := by decide +kernel
private theorem validJet32 : checkJet 32 := by decide +kernel
private theorem validJet33 : checkJet 33 := by decide +kernel
private theorem validJet34 : checkJet 34 := by decide +kernel
private theorem validJet35 : checkJet 35 := by decide +kernel
private theorem validJet36 : checkJet 36 := by decide +kernel

private theorem allJets (i : Fin 37) : checkJet i.val := by
  fin_cases i
  · exact validJet0
  · exact validJet1
  · exact validJet2
  · exact validJet3
  · exact validJet4
  · exact validJet5
  · exact validJet6
  · exact validJet7
  · exact validJet8
  · exact validJet9
  · exact validJet10
  · exact validJet11
  · exact validJet12
  · exact validJet13
  · exact validJet14
  · exact validJet15
  · exact validJet16
  · exact validJet17
  · exact validJet18
  · exact validJet19
  · exact validJet20
  · exact validJet21
  · exact validJet22
  · exact validJet23
  · exact validJet24
  · exact validJet25
  · exact validJet26
  · exact validJet27
  · exact validJet28
  · exact validJet29
  · exact validJet30
  · exact validJet31
  · exact validJet32
  · exact validJet33
  · exact validJet34
  · exact validJet35
  · exact validJet36

private theorem cachedJetRow_eq {n : ℤ} (hn : n ∈ finiteNodes) : cachedJetRow n = jetRow n := by
  let k := serial ((⟨n,hn⟩,false) : FinIndex)
  have h : n = listedNode k.val := (serial_correct (⟨n,hn⟩,false)).1
  have he : listedNode (2*(k.val/2)) = listedNode k.val := by
    unfold listedNode
    rw [show 2*(k.val/2)/2 = k.val/2 by omega]
  have h' := allJets ⟨k.val/2, by omega⟩
  change cachedJetRow (listedNode (2*(k.val/2))) = jetRow (listedNode (2*(k.val/2))) at h'
  rw [he,← h] at h'
  exact h'

theorem fastFactor_eq {n : ℤ} (hn : n ∈ finiteNodes) : fastFactor n = factorB n := by
  rw [fastFactor, cachedJetRow_eq hn]
  rfl

theorem fastShift_eq {n : ℤ} (hn : n ∈ finiteNodes) : fastShift n = shiftJetB n := by
  rw [fastShift, cachedJetRow_eq hn]
  rfl

theorem fastBg_eq {n : ℤ} (hn : n ∈ finiteNodes) {j : ℕ} (hj : j ≤ 1) :
    fastBg n j = Compact.backgroundB true j (RB.ofInt n) := by
  rw [fastBg, cachedJetRow_eq hn]
  interval_cases j <;> rfl

theorem fastDirect_eq {n : ℤ} (hn : n ∈ finiteNodes) {j : ℕ} (hj : j ≤ 1) :
    fastDirect n j = Compact.periodicDirectB .double 0 j (RB.ofInt n) := by
  rw [fastDirect, cachedJetRow_eq hn]
  interval_cases j <;> rfl

theorem fastPeriodic_eq {n : ℤ} (hn : n ∈ finiteNodes) {j : ℕ} (hj : j ≤ 1) :
    fastPeriodic n j = periodicB .double 0 j (RB.ofInt n) := by
  rw [fastPeriodic, cachedJetRow_eq hn]
  interval_cases j <;> rfl

end Vortex.Repulsive.Rows.Packing

