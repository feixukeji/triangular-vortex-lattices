import ExactCertificates.TaylorDual
import ExactCertificates.Indexing

/-!
# A finite Taylor basis for all signed waves

The first four coordinates carry the prescribed free terms. The
remaining 74 use the checked serial ordering of the interpolation
matrix. The transformed poles use two initial conditions, then the
exact recurrence. The direct poles use no initial quadrature.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Set Pole Bounds Vortex.Repulsive Interpolation
open scoped Real
namespace Compact.Fast
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800

def PoleIndex (n : ℤ) := n = 0 ∨ n ∈ finiteNodes ∧ n ∉ coreNodes

structure Basis where
  seed : Order → ℤ → Panel → ℕ → RB
  harmonic : Bool → Order → ℤ → Panel → Boxes

structure Basis.Valid (B : Basis) : Prop where
  initial : ∀ j n, PoleIndex n → ∀ i k, k ≤ 1 →
    (B.seed j n i k).Mem (iteratedDeriv k (poleDual j n) (center i))
  harmonic : ∀ dual j n, ∀ i : Panel, ∀ t ∈ Icc (left i) (right i),
    Model (if dual then periodicDual j n else periodicDirect j n)
      (center i) t (order i) (B.harmonic dual j n i)

theorem PoleIndex.residue {n : ℤ} (hn : PoleIndex n) : n % 36 ∈ residues := by
  rcases hn with rfl | ⟨hm,_⟩
  · decide
  · exact ((mem_finiteNodes n).mp hm).1.2

def Basis.simple (B : Basis) (i : Panel) (n : ℤ) :=
  Radial.propagate i n (fun k => backgroundB true k (centerB i)) (B.seed .simple n i)

def Basis.dualJets (B : Basis) (i : Panel) (n : ℤ) : Order → Boxes
  | .simple => B.simple i n
  | .double => Radial.propagate i n (B.simple i n) (B.seed .double n i)

def Basis.pole (B : Basis) (dual : Bool) (j : Order) (n : ℤ) (i : Panel) : Boxes :=
  if dual then
    taylorBoxes (order i) (B.dualJets i n j) (decayLimit 14 408 69 (order i) (leftB i))
  else taylorBoxes (order i) (Radial.directJets i n j) (directLimit 120 (order i))

variable {B : Basis} {i : Panel} {n : ℤ} {t σ : ℝ} {S : RB}

theorem Basis.Valid.dual_mem (h : B.Valid) (hn : PoleIndex n) (i : Panel) (j : Order) (k : ℕ) :
    (B.dualJets i n j k).Mem (iteratedDeriv k (poleDual j n) (center i)) := by
  have hs : ∀ l, (B.simple i n l).Mem (iteratedDeriv l (poleDual .simple n) (center i)) :=
    Radial.propagate_mem .simple hn.residue i (fun l => backgroundB_mem true l (center_mem i))
      (h.initial .simple n hn i)
  cases j
  · exact hs k
  · exact Radial.propagate_mem .double hn.residue i hs (h.initial .double n hn i) k

theorem Basis.Valid.pole_model (h : B.Valid) (hn : PoleIndex n)
    (ht : t ∈ Icc (left i) (right i)) (dual : Bool) (j : Order) :
    Model (if dual then poleDual j n else poleColumn j n) (center i) t
      (order i) (B.pole dual j n i) := by
  have hl := (bounds i).1
  cases dual
  · have hb : (directLimit 120 (order i)).Mem ((15*π/18)^(order i) * 120) := by
      simpa using directLimit_mem 120 (order i)
    exact taylor (order_ge i) (poleColumn_smooth j n _)
      (fun k _ => Radial.directJets_mem hn.residue i j k) hb
      (fun u hu => pole_direct_bound j n _ (hl.trans (segment ht hu).1))
  · have hb : (decayLimit 14 408 69 (order i) (leftB i)).Mem
        (14^(order i)*408*Real.exp (-(69/100)*left i)) := by
      simpa using decayLimit_mem 14 408 69 (order i) (left_mem i)
    refine taylor (order_ge i) ((poleBand j n).spectrum.dual.normalized.smooth _)
      (fun k _ => h.dual_mem hn i j k) hb ?_
    intro u hu
    have hu' := (segment ht hu).1
    refine (pole_dual_decay j n _ (hl.trans hu')).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu'])) (by positivity)

def Basis.unitColumn (B : Basis) (S : RB) (i : Panel) (n : ℤ) (b : Bool) :=
  signedBoxes S fun dual =>
    if n ∈ coreNodes then B.harmonic dual (Interpolation.order b) n i
    else B.pole dual (Interpolation.order b) n i

theorem Basis.Valid.unit_model (h : B.Valid) (hS : S.Mem σ)
    (ht : t ∈ Icc (left i) (right i)) (hn : n ∈ finiteNodes) (b : Bool) :
    Model (column σ n b) (center i) t (order i) (B.unitColumn S i n b) := by
  apply Model.signed hS
  intro d
  by_cases hc : n ∈ coreNodes
  · simp only [direct,Interpolation.dual,hc,ite_true]
    exact h.harmonic d _ _ _ _ ht
  · simp only [direct,Interpolation.dual,hc,ite_false]
    exact h.pole_model (.inr ⟨hn,hc⟩) ht d _

def Basis.columnB (B : Basis) (S : RB) (i : Panel) : ℕ → Boxes
  | 0 => signedBoxes S (fun d => backgroundBoxes d i)
  | 1 => signedBoxes S (fun d => B.harmonic d .double 0 i)
  | 2 => signedBoxes S (fun d => B.pole d .double 0 i)
  | 3 => signedBoxes S (fun d => B.pole d .simple 0 i)
  | k+4 => B.unitColumn S i (listedNode k) (listedSlope k)

noncomputable def signal (σ : ℝ) : ℕ → ℝ → ℝ
  | 0 => signed σ periodicProduct backgroundDual
  | 1 => signed σ (periodicDirect .double 0) (periodicDual .double 0)
  | 2 => signed σ (poleColumn .double 0) (poleDual .double 0)
  | 3 => signed σ (poleColumn .simple 0) (poleDual .simple 0)
  | k+4 => column σ (listedNode k) (listedSlope k)

theorem listed_member {k : ℕ} (hk : k < 74) : listedNode k ∈ finiteNodes := by
  let j := serial.symm ⟨k,hk⟩
  have h := (serial_correct j).1
  simp only [j,Equiv.apply_symm_apply] at h
  rw [← h]
  exact j.1.property

theorem Basis.Valid.column_model (h : B.Valid) (hS : S.Mem σ)
    (ht : t ∈ Icc (left i) (right i)) (k : ℕ) (hk : k < 78) :
    Model (signal σ k) (center i) t (order i) (B.columnB S i k) := by
  rcases k with _|_|_|_|k
  · exact Model.signed hS (fun d => background_model d ht)
  · exact Model.signed hS (fun d => h.harmonic d .double 0 i t ht)
  · exact Model.signed hS (fun d => h.pole_model (.inl rfl) ht d .double)
  · exact Model.signed hS (fun d => h.pole_model (.inl rfl) ht d .simple)
  · exact h.unit_model hS ht (listed_member (by omega)) _

end Compact.Fast
end
end TriangularVortexLattices.ExactCertificates
