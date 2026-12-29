import ExactCertificates.TaylorPeriodic
import ExactEnergy.RepulsiveFree

/-!
# Synthesis of the Taylor coefficients for a finite solve

For each sign, the four free columns and the 74 solved columns are
modeled with the same center and order. Their coefficients need only
be enclosed by real balls. The wave and derivative identities include
the quadrature radii, propagated by ordinary interval arithmetic.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open MeasureTheory Spectrum Pole SQC Bounds Set Vortex.Repulsive
open Interpolation
open scoped Real
namespace Compact
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

def backgroundB (dual : Bool) (d : ℕ) (t : RB) : RB :=
  (sumC fun i : Fin 16 => (aB i).mul (waveAtB dual d t (uB i.val))).reB

section
attribute [local instance] Expansion.finiteMeasure Expansion.finiteSingleton

theorem background_expansion (dual : Bool) (d : ℕ) (t : ℝ) :
    iteratedDeriv d (if dual then backgroundDual else periodicProduct) t =
    (∑ i : Fin 16, periodicExpansion.a i * waveAt dual d t (periodicExpansion.u i)).re := by
  rw [← background_direct]
  cases dual <;> simp only [Bool.false_eq_true,ite_false,ite_true,backgroundDual,Waves.iterated,
    Waves.moment,integral_count] <;> apply congrArg Complex.re <;>
    refine Finset.sum_congr rfl fun i _ => ?_ <;> rw [Waves.term,Waves.coeff]
  · change rate (bandWidth (periodicExpansion.u i))^d * periodicExpansion.a i *
      Complex.exp (rate (bandWidth (periodicExpansion.u i)) * t) = periodicExpansion.a i *
      (rate (bandWidth (periodicExpansion.u i))^d * 1 *
      Complex.exp (rate (bandWidth (periodicExpansion.u i)) * t))
    ring
  · let y := bandWidth (periodicExpansion.u i)
    change (rate y⁻¹)^d * (y⁻¹ * periodicExpansion.a i) * Complex.exp (rate y⁻¹ * t) =
      periodicExpansion.a i * ((rate y⁻¹)^d * y⁻¹ * Complex.exp (rate y⁻¹ * t))
    ring
end

theorem backgroundB_mem (dual : Bool) (d : ℕ) {T : RB} {t : ℝ} (ht : T.Mem t) :
    (backgroundB dual d T).Mem (iteratedDeriv d (if dual then backgroundDual else periodicProduct) t) := by
  rw [background_expansion]
  exact CB.mem_reB (Bounds.sum_mem fun i => CB.mem_mul (a_mem i)
    (waveAt_mem _ _ ht (u_mem i.val)))

def backgroundBoxes (dual : Bool) (i : Panel) :=
  taylorBoxes (order i) (fun k => backgroundB dual k (centerB i))
    (if dual then decayLimit 14 816 69 (order i) (leftB i) else directLimit 240 (order i))

theorem background_model (dual : Bool) {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (if dual then backgroundDual else periodicProduct) (center i) t
      (order i) (backgroundBoxes dual i) := by
  have hl := (bounds i).1
  have hd (k : ℕ) (_ : k < order i) := backgroundB_mem dual k (center_mem i)
  cases dual
  · have hb : (directLimit 240 (order i)).Mem ((15*π/18)^(order i) * 240) := by
      simpa using directLimit_mem 240 (order i)
    have hs : ContDiff ℝ (order i) periodicProduct := by
      rw [← background_direct]
      exact backgroundBand.spectrum.normalized.smooth _
    refine taylor (order_ge i) hs hd hb ?_
    intro u hu
    rw [← background_direct]
    exact (band_direct_bound backgroundBand _ (hl.trans (segment ht hu).1)).trans
      (mul_le_mul_of_nonneg_left background_mass (by positivity))
  · have hb : (decayLimit 14 816 69 (order i) (leftB i)).Mem
        (14^(order i)*816*Real.exp (-(69/100)*left i)) := by
      simpa using decayLimit_mem 14 816 69 (order i) (left_mem i)
    refine taylor (order_ge i) (background_smooth _) hd hb ?_
    intro u hu
    have hu' := (segment ht hu).1
    refine (background_derivative _ (hl.trans hu')).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu'])) (by positivity)

def addBoxes (a b : Boxes) : Boxes := fun k => (a k).add (b k)
def scaleBoxes (r : RB) (a : Boxes) : Boxes := fun k => r.mul (a k)
def signedBoxes (s : RB) (a : Bool → Boxes) := addBoxes (a false) (scaleBoxes s (a true))

def sumBoxes {ι : Type} (s : Finset ι) (a : ι → Boxes) : Boxes := fun k =>
  ⟨∑ j ∈ s, (a j k).mid, ∑ j ∈ s, (a j k).rad⟩

theorem Model.sum {ι : Type} {x t : ℝ} {m : ℕ} {a : ι → Boxes} {f : ι → ℝ → ℝ}
    (s : Finset ι) (ha : ∀ j, Model (f j) x t m (a j)) :
    Model (∑ j ∈ s, f j) x t m (sumBoxes s a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : sumBoxes ∅ a = fun j => if j = 0 then RB.zero else RB.zero := by
      funext k
      simp [sumBoxes,RB.zero]
    rw [Finset.sum_empty,he]
    exact Model.constant RB.mem_zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have he : sumBoxes (insert j s) a = fun k => (a j k).add (sumBoxes s a k) := by
      funext k
      simp only [sumBoxes, Finset.sum_insert hj,RB.add]
    rw [he]
    exact (ha j).add ih

theorem Model.signed {s : RB} {σ x t : ℝ} {m : ℕ} {a : Bool → Boxes} {f g : ℝ → ℝ}
    (hs : s.Mem σ) (ha : ∀ dual : Bool, Model (if dual then g else f) x t m (a dual)) :
    Model (Pole.signed σ f g) x t m (signedBoxes s a) :=
  (ha false).add ((ha true).scale hs)

def columnBoxes (s : RB) (i : Panel) (j : FinIndex) :=
  signedBoxes s (fun dual =>
    if j.1.val ∈ coreNodes then periodicBoxes dual (Interpolation.order j.2) j.1 i
    else poleBoxes dual (Interpolation.order j.2) j.1 i)

theorem column_model {s : RB} {σ : ℝ} (hs : s.Mem σ)
    {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) (j : FinIndex) :
    Model (column σ j.1 j.2) (center i) t (order i) (columnBoxes s i j) := by
  apply Model.signed hs
  intro d
  by_cases hj : j.1.val ∈ coreNodes
  · simp only [direct,Interpolation.dual,hj,ite_true]
    exact periodic_model d _ _ ht
  · simp only [direct,Interpolation.dual,hj,ite_false]
    exact pole_model d _ (finite_bound j.1).1 (finite_bound j.1).2 ht

def waveBoxes (s : RB) (X : FinIndex → RB) (i : Panel) :=
  sumBoxes Finset.univ (fun j => scaleBoxes (X j) (columnBoxes s i j))

theorem wave_model {s : RB} {σ : ℝ} (hs : s.Mem σ)
    {X : FinIndex → RB} {x : Coeff FinIndex} (hx : ∀ j, (X j).Mem (x j))
    {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (Vortex.Repulsive.wave σ x) (center i) t (order i) (waveBoxes s X i) := by
  have he : Vortex.Repulsive.wave σ x =
      ∑ j : FinIndex, fun u => x j * column σ j.1 j.2 u := by
    funext u
    rw [wave_eq_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [he]
  exact Model.sum _ (fun j => (column_model hs ht j).scale (hx j))

structure FreeBoxes where
  background : RB
  periodic : RB
  doublePole : RB
  simplePole : RB

def FreeBoxes.Mem (b : FreeBoxes) (f : Free) : Prop :=
  b.background.Mem f.background ∧ b.periodic.Mem f.periodic ∧
    b.doublePole.Mem f.doublePole ∧ b.simplePole.Mem f.simplePole

def FreeBoxes.wave (b : FreeBoxes) (s : RB) (i : Panel) :=
  addBoxes (addBoxes (addBoxes
    (scaleBoxes b.background (signedBoxes s (fun d => backgroundBoxes d i)))
    (scaleBoxes b.periodic (signedBoxes s (fun d => periodicBoxes d .double 0 i))))
    (scaleBoxes b.doublePole (signedBoxes s (fun d => poleBoxes d .double 0 i))))
    (scaleBoxes b.simplePole (signedBoxes s (fun d => poleBoxes d .simple 0 i)))

theorem free_model {s : RB} {σ : ℝ} (hs : s.Mem σ)
    {b : FreeBoxes} {f : Free} (hb : b.Mem f)
    {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (f.wave σ) (center i) t (order i) (b.wave s i) := by
  unfold Free.wave FreeBoxes.wave
  refine Model.add (Model.add (Model.add ?_ ?_) ?_) ?_
  · exact (Model.signed hs (fun d => background_model d ht)).scale hb.1
  · exact (Model.signed hs (fun d => periodic_model d .double 0 ht)).scale hb.2.1
  · exact (Model.signed hs (fun d => pole_model d .double (le_refl 0) (by decide) ht)).scale hb.2.2.1
  · exact (Model.signed hs (fun d => pole_model d .simple (le_refl 0) (by decide) ht)).scale hb.2.2.2

theorem approximation_model {s : RB} {σ : ℝ} (hs : s.Mem σ) (I : FiniteInverse σ)
    {b : FreeBoxes} {f : Free} (hb : b.Mem f)
    {g : ℝ → ℝ} {X : FinIndex → RB}
    (hx : ∀ j, (X j).Mem (coefficients I (g+f.wave σ) j))
    {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (approximation I g (f.wave σ)) (center i) t (order i)
      (addBoxes (b.wave s i) (waveBoxes s X i)) :=
  (free_model hs hb ht).add (wave_model hs hx ht)

end Compact
end
end TriangularVortexLattices.ExactCertificates
