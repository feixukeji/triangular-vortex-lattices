import ExactEnergy.RepulsiveJetCache
import ExactEnergy.RepulsiveFastRows

/-!
# Certification of the stored solution rows
-/

section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical
namespace Vortex.Repulsive
namespace Rows
open Elimination SQC Bounds
variable {z σ d a t : ℝ}

open Compact Pole
namespace Packing

set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

def Seeds : Prop := ∀ j : Pole.Order, ∀ {m : ℤ}, m ∈ finiteNodes → ∀ {i : ℕ}, i ≤ 1 →
  (Radial.seedZero j m i).Mem (iteratedDeriv i (poleDual j 0) m)

variable {n : ↥finiteNodes} {D A S U : RB} {k : Profile} {u : ℝ}

lemma normalizer_eq {m : ℤ} (hm : m ∈ finiteNodes) (v d : RB) (s : Bool) :
    normalizer m v d s = jetB m v d s := by
  rw [normalizer,fastFactor_eq hm,fastShift_eq hm,jetB]

lemma background_eq (S : RB) (n : ↥finiteNodes) :
    backgroundJet S n = DataJet.background S (RB.ofInt n) := by
  simp only [backgroundJet,DataJet.fromDerivatives,fastBg_eq n.property (by decide : 0 ≤ 1),
    fastBg_eq n.property (by decide : 1 ≤ 1),DataJet.background]

lemma periodic_eq (S : RB) (n : ↥finiteNodes) :
    periodicJet S n = DataJet.periodic S (RB.ofInt n) := by
  simp only [periodicJet,DataJet.fromDerivatives,fastPeriodic_eq n.property (by decide : 0 ≤ 1),
    fastPeriodic_eq n.property (by decide : 1 ≤ 1),fastDirect_eq n.property (by decide : 0 ≤ 1),
    fastDirect_eq n.property (by decide : 1 ≤ 1),DataJet.periodic]

lemma poleJet_mem (H : Seeds) (s : Pole.Order) (hs : S.Mem σ) :
    (poleJet s S n).Mem (signed σ (poleColumn s 0) (poleDual s 0)) (n:ℝ) := by
  have h := finite_node n
  obtain ⟨hv,hd⟩ := off_center s (n := 0) (by decide) h.2 h.1.ne'
  have hd' : ContDiff ℝ 1 (poleDual s 0) := (poleBand s 0).spectrum.dual.normalized.smooth _
  have hv' := H s n.property (by decide : 0 ≤ 1)
  have he' := H s n.property (by decide : 1 ≤ 1)
  rw [iteratedDeriv_zero] at hv'
  rw [iteratedDeriv_one] at he'
  refine (DataJet.zero_mem (poleColumn_smooth _ _ _) hv hd).add (DataJet.Mem.scale ?_ hs)
  exact ⟨hv',he',hd'.differentiable (by simp) _⟩

lemma waveJet_mem (H : Seeds) {B : FreeBoxes} {b : Free} (hb : B.Mem b) (hs : S.Mem σ) :
    (waveJet B S n).Mem (b.wave σ) (n:ℝ) := by
  rw [waveJet,background_eq,periodic_eq]
  have ht := RB.mem_ofInt n.val
  exact ((((DataJet.background_mem (n := n) hs ht).scale hb.1).add
    ((DataJet.periodic_mem hs ht).scale hb.2.1)).add
    ((poleJet_mem H .double hs).scale hb.2.2.1)).add ((poleJet_mem H .simple hs).scale hb.2.2.2)

theorem right_mem (H : Seeds) (hd : 1 ≤ d) (hD : D.Mem d) (ha : A.Mem a) (hs : S.Mem σ)
    {i : ℕ} (hi : i ≤ degreeBound k) : Contains (right k D A S i) (rhs k d a σ i) := by
  intro j
  have ht := RB.mem_ofInt j.1.val
  have hv := valueB_mem j.1.property hi
  have hw := slopeB_mem j.1.property hi
  have hF := (DataJet.targetBase_mem hD ha ht hi).add
    (waveJet_mem H (n := j.1) (freeB_mem hd hD hs hi) hs)
  have hR := DataJet.targetR_mem k hD ha ht
  rw [right,← (serial_correct j).1,← (serial_correct j).2,normalizer_eq j.1.property,
    fastBase_eq _ _ _ j.1.property,fastR_eq _ _ _ j.1.property,packedValue_eq j.1.property hi,
    packedSlope_eq j.1.property hi]
  exact jet_mem (finite_node j.1).2 (RB.mem_add hF.val (RB.mem_mul hR.val hv))
    (RB.mem_add hF.der (RB.mem_sub (RB.mem_mul hR.der hv) (RB.mem_mul hR.val hw))) _

theorem edgeRight_mem (H : Seeds) (hu : U.Mem u) {B : FreeBoxes} {b : Free} (hb : B.Mem b)
    (hs : S.Mem σ) :
    Contains (edgeRight U B S) (finiteRows (envelope u + b.wave σ)) := by
  intro j
  have hF := (envelopeJet_mem hu (finite_node j.1)).add
    (waveJet_mem H (n := j.1) hb hs)
  rw [edgeRight,← (serial_correct j).1,← (serial_correct j).2,normalizer_eq j.1.property]
  exact jet_mem (finite_node j.1).2 hF.val hF.der _

variable {plus : Bool} {Y : ℕ → RB} {y : Coeff FinIndex} {B : FreeBoxes} {b : Free}
    {v : ℤ}

theorem computed_valid (I : FiniteInverse σ) (h : CloseMatrix σ plus)
    (hb : B.Mem b) (hy : Contains Y y) (hc : (computed plus B Y v).check) :
    (computed plus B Y v).Valid b (I.V (-y)) := by
  simp only [computed,Bool.and_eq_true,decide_eq_true_eq,fastProduct_eq] at hc
  obtain ⟨rfl',hc⟩ := hc
  subst v
  have hh : (solve plus B Y).check := by
    simp only [solve,check,Bool.and_eq_true,decide_eq_true_eq]
    exact hc
  have hv := solve_valid I h hb hy hh
  exact ⟨hv.free,hv.contains,hv.size⟩

theorem rows_valid (H : Seeds) (I : FiniteInverse σ) (h : CloseMatrix σ plus)
    (hd : 1 ≤ d) (hD : D.Mem d) (ha : A.Mem a) (hs : S.Mem σ)
    (hc : ∀ i ≤ degreeBound k, (rows k D A S plus i).check) :
    ValidTable (rows k D A S plus) I k d a :=
  fun i hi => computed_valid I h (freeB_mem hd hD hs hi) (right_mem H hd hD ha hs hi) (hc i hi)

theorem edge_minus (H : Seeds) (I : FiniteInverse (-1)) (h : CloseMatrix (-1) false)
    (hu : U.Mem u) (hc : (edge U false).check) :
    (edge U false).Valid (repulsiveFree (-1) 1)
      (finiteSolution I (envelope u) (repulsiveFree (-1) 1)) :=
  computed_valid I h minusFree_mem (edgeRight_mem H hu minusFree_mem minusBall_mem) hc

theorem edge_plus (H : Seeds) (I : FiniteInverse 1) (h : CloseMatrix 1 true)
    (hu : U.Mem u) (hc : (edge U true).check) :
    (edge U true).Valid (repulsiveFree 1 1)
      (finiteSolution I (envelope u) (repulsiveFree 1 1)) :=
  computed_valid I h plusFree_mem (edgeRight_mem H hu plusFree_mem plusBall_mem) hc

end Packing

end Rows
end Vortex.Repulsive
end
