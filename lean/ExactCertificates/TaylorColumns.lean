import ExactCertificates.TaylorAssembly

/-!
# Compact sign certificates from the coefficient tables

Explicit formulas for each side include the signed free terms and the
finite solution. On the transformed side of the bilateral problem all
target terms vanish, and the first test can always cancel one power.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Set Elimination Vortex.Repulsive Interpolation
namespace Compact
set_option maxRecDepth 4000
set_option maxHeartbeats 1250000

def signedRowB (S : RB) (b : FreeBoxes) (X : FinIndex → RB) (i : Panel) :=
  addBoxes (b.wave S i) (waveBoxes S X i)

theorem signedRow_model {s : RB} {σ : ℝ} (hs : s.Mem σ)
    {b : FreeBoxes} {f : Free} (hb : b.Mem f)
    {X : FinIndex → RB} {x : Coeff FinIndex} (hx : ∀ j, (X j).Mem (x j))
    {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (f.wave σ + Vortex.Repulsive.wave σ x) (center i) t (order i) (signedRowB s b X i) :=
  (free_model hs hb ht).add (wave_model hs hx ht)

def halfBoxes (S : RB) (M P : Boxes) :=
  scaleBoxes (RB.ofFrac 1 2) (addBoxes M (scaleBoxes S P))

theorem half_model {s : RB} {σ : ℝ} (hs : s.Mem σ)
    {m p : ℝ → ℝ} {M P : Boxes} {i : Panel} {t : ℝ}
    (hm : Model m (center i) t (order i) M) (hp : Model p (center i) t (order i) P) :
    Model (half σ m p) (center i) t (order i) (halfBoxes s M P) := by
  have hv : (RB.ofFrac 1 2).Mem (1/2) := by simpa using RB.mem_ofFrac 1 (q := 2) (by decide)
  exact (hm.add (hp.scale hs)).scale hv

def gaussianBoxes (D A : RB) (i : Panel) := scaleBoxes A (dampedBoxes (sigmaB D) i)

theorem gaussian_model {D A : RB} {d a : ℝ} (hd : D.Mem d) (hd' : 0 ≤ sigma d) (ha : A.Mem a)
    {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (fun u => a * Real.exp (-sigma d*u)) (center i) t (order i) (gaussianBoxes D A i) :=
  (damped_model (sigma_mem hd) hd' ht).scale ha

def baseBoxes (D A C L : RB) (i : Panel) :=
  let g := gaussianBoxes D A i
  addBoxes (scaleBoxes C (pad (order i) g))
    (scaleBoxes L.neg (Model.hornerBoxes lagCoeffB (centerB i) g (order i) 10))

theorem base_model {D A C L : RB} {d a c ell : ℝ}
    (hd : D.Mem d) (hd' : 0 ≤ sigma d) (ha : A.Mem a) (hc : C.Mem c) (hl : L.Mem ell)
    {i : Panel} {t : ℝ} (ht : t ∈ Icc (left i) (right i)) :
    Model (base d a c ell) (center i) t (order i+10) (baseBoxes D A C L i) := by
  let g := fun u => a * Real.exp (-sigma d*u)
  have he : base d a c ell = (fun u => c*g u) + (fun u => -ell*(Far.lag u*g u)) := by
    funext u
    rw [Pi.add_apply,base]
    unfold g
    ring
  rw [he]
  have hg := gaussian_model hd hd' ha ht
  exact ((hg.pad_to (le_trans (by decide) (order_ge i)) 10).scale hc).add
    ((lag_model hg).scale (RB.mem_neg hl))

def qBoxes (D A : RB) (C L : ℕ → RB) (Y : Panel → ℕ → Boxes) (i : Panel) (j : ℕ) :=
  addBoxes (baseBoxes D A (C j) (L j) i) (pad (order i) (Y i j))

def rBoxes (k : Profile) (D A : RB) (i : Panel) :=
  pad (order i+2) (numeratorBoxes k i (gaussianBoxes D A i))

theorem checked_target {k : Profile} {f : ℕ → RB}
    (hf : ∀ j < degreeBound k, (f j).Mem (fraction k j))
    {D A : RB} {d a : ℝ} (hd : D.Mem d) (hd' : 0 ≤ sigma d) (ha : A.Mem a)
    {C L : ℕ → RB} {c ell : ℕ → ℝ}
    (hc : ∀ j ≤ degreeBound k, (C j).Mem (c j)) (hl : ∀ j ≤ degreeBound k, (L j).Mem (ell j))
    {Y : Panel → ℕ → Boxes} {y : ℕ → ℝ → ℝ}
    (hy : ∀ i j, j ≤ degreeBound k → ∀ t ∈ Icc (left i) (right i),
      Model (y j) (center i) t (order i) (Y i j))
    {cancel : Bool} (h₀ : cancel → numerator k 0 = 0)
    (h : ∀ i, checkPanel (degreeBound k) cancel i
      (assembled (degreeBound k) f (qBoxes D A C L Y) (rBoxes k D A) i)) :
    Checked k (fun j => base d a (c j) (ell j) + y j)
      (fun t => numerator k t * (a * Real.exp (-sigma d*t))) := by
  refine checked_of_models hf ?_ ?_ (fun hh => by rw [h₀ hh,zero_mul]) h
  · intro i j hj t ht
    exact (base_model hd hd' ha (hc j hj) (hl j hj) ht).add
      ((hy i j hj t ht).pad_to (le_trans (by decide) (order_ge i)) 10)
  · intro i t ht
    exact (numerator_model k (gaussian_model hd hd' ha ht)).pad_to (by omega) 9

def zeroBoxes : Boxes := fun _ => RB.zero

theorem checked_dual {k : Profile} {f : ℕ → RB}
    (hf : ∀ j < degreeBound k, (f j).Mem (fraction k j))
    {Y : Panel → ℕ → Boxes} {y : ℕ → ℝ → ℝ}
    (hy : ∀ i j, j ≤ degreeBound k → ∀ t ∈ Icc (left i) (right i),
      Model (y j) (center i) t (order i) (Y i j))
    (h : ∀ i, checkPanel (degreeBound k) true i (assembled (degreeBound k) f
      (fun i j => pad (order i) (Y i j)) (fun _ => zeroBoxes) i)) :
    Checked k y (fun _ => 0) := by
  refine checked_of_models hf ?_ ?_ (fun _ => rfl) h
  · intro i j hj t ht
    exact (hy i j hj t ht).pad_to (le_trans (by decide) (order_ge i)) 10
  · intro i t ht
    have he : zeroBoxes = fun j => if j = 0 then RB.zero else RB.zero := by
      funext j
      simp [zeroBoxes]
    rw [he]
    exact Model.constant RB.mem_zero

end Compact
end
end TriangularVortexLattices.ExactCertificates
