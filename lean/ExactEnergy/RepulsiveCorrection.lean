import ExactEnergy.RepulsiveFinite

/-!
# Correcting the remaining tail jets

We solve only for the residual on the infinite tail. The finite changes
are forced by back substitution. The resulting signed series has exact
double zeros on the finite set and cancels the prescribed tail jets.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

variable {σ : ℝ} {X Y R H : ℝ → ℝ}

def FiniteZeros (F : ℝ → ℝ) :=
  ∀ n ∈ finiteNodes, F n = 0 ∧ deriv F n = 0

def AllZeros (F : ℝ → ℝ) :=
  ∀ n ∈ nodes, F n = 0 ∧ deriv F n = 0

lemma zero_jets_of_zero_coord {n : ℤ} (hn : n ∈ nodes)
    (hy : ∀ b, coordinate Y n b = 0) : Y n = 0 ∧ deriv Y n = 0 := by
  have hq : 0 < nodeQ (n%36) :=
    (by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hn.2)
  have hr : Real.exp (jetRate n * n) / nodeQ (n%36) ≠ 0 := by positivity
  have hv : Y n = 0 := (mul_eq_zero.mp (show
    Real.exp (jetRate n * n) / nodeQ (n%36) * Y n = 0 from hy false)).resolve_left hr
  have hd : deriv Y n + jetShift n * Y n = 0 := (mul_eq_zero.mp (show
    Real.exp (jetRate n * n) / nodeQ (n%36) * (deriv Y n + jetShift n * Y n) = 0 from
      hy true)).resolve_left hr
  exact ⟨hv,by simpa only [hv,mul_zero,add_zero] using hd⟩

structure TailBudget (R : ℝ → ℝ) : Prop where
  summable : Summable (fun m : tailNodes => profileJetNorm R m)
  cost : 40145 * 1360001 * (∑' m : tailNodes, profileJetNorm R m) /
    (1-1/10^12) ≤ 1/10^7

structure Correction (R H : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 H
  curvature : ∀ t, 0 ≤ t → |iteratedDeriv 2 H t| / 2 ≤ 1/10^7
  finite : FiniteZeros H
  exactZeros : AllZeros (R + H)

theorem correct_tail (hσ : |σ| = 1) (I : FiniteInverse σ)
    (hr : AtPositiveNodes R) (hf : FiniteZeros R) (hb : TailBudget R) :
    ∃ H, Signed σ H ∧ Correction R H := by
  let y := -tailRows R hb.summable
  obtain ⟨x,z,h₁,h₂,hz,_,hx⟩ := tail_correction hσ I y
  let H := combined σ (Interpolation.join x z)
  have hs : Signed σ H := signed_combined σ x z
  have hH : FiniteZeros H := by
    intro n hn
    apply zero_jets_of_zero_coord ((mem_finiteNodes n).mp hn).1
    intro b
    have he := finite_action σ x z (⟨n,hn⟩,b)
    rw [h₁] at he
    exact (combined_coordinate (join_norm x z) σ n b).unique he
  refine ⟨H,hs,hs.smooth,?_,hH,?_⟩
  · intro t ht
    have he : ‖y‖ = ∑' m : tailNodes, profileJetNorm R m := by
      rw [show y = -tailRows R hb.summable from rfl,norm_neg,tailRows_norm]
    have he' := hb.cost
    rw [← he] at he'
    apply (combined_curvature (join_norm x z) hσ ht).trans
    rw [mul_div_assoc] at he'
    linarith only [hx,hz,he']
  · intro n hn
    by_cases h : n ∈ finiteNodes
    · rw [deriv_add (hr.diff hn) (hs.smooth.differentiable (by norm_num) _),Pi.add_apply,
        (hf n h).1,(hf n h).2,(hH n h).1,(hH n h).2,add_zero]
      exact ⟨rfl,rfl⟩
    apply zero_jets_of_coordinates hn (hr.diff hn) (hs.smooth.differentiable (by norm_num) _)
    intro b
    have he := tail_action hσ x z (⟨n,hn,h⟩,b)
    rw [h₂] at he
    exact (combined_coordinate (join_norm x z) σ n b).unique he

theorem correct_residual (hσ : |σ| = 1) (I : FiniteInverse σ) {g b : ℝ → ℝ}
    (hg : AtPositiveNodes g) (hb : Signed σ b) (ht : TailBudget (residual I g b)) :
    ∃ H, Signed σ (approximation I g b + H) ∧ Correction (residual I g b) H := by
  obtain ⟨H,h,h'⟩ := correct_tail hσ I (residual_nodes I hg hb)
    (fun _ hn => residual_jets I hg hb hn) ht
  exact ⟨H,(approximation_signed I hb).add h,h'⟩

def half (σ : ℝ) (X Y : ℝ → ℝ) (t : ℝ) := (1/2)*(X t + σ*Y t)

lemma half_add (σ : ℝ) (X Y Z W : ℝ → ℝ) :
    half σ (X+Y) (Z+W) = half σ X Z + half σ Y W := by
  funext t
  simp only [half,Pi.add_apply]
  ring

lemma half_jets {n : ℤ} (σ : ℝ) (hx : DifferentiableAt ℝ X n) (hy : DifferentiableAt ℝ Y n)
    (hx' : X n = 0 ∧ deriv X n = 0) (hy' : Y n = 0 ∧ deriv Y n = 0) :
    half σ X Y n = 0 ∧ deriv (half σ X Y) n = 0 := by
  have hd : deriv (half σ X Y) n = (1/2)*(deriv X n + σ*deriv Y n) :=
    ((hx.hasDerivAt.add (hy.hasDerivAt.const_mul σ)).const_mul (1/2)).deriv
  rw [hd]
  simp [half,hx',hy']

lemma Correction.half {S F : ℝ → ℝ} (hx : Correction R H) (hy : Correction S F)
    (hr : AtPositiveNodes R) (hs : AtPositiveNodes S) (hσ : |σ| = 1) :
    Correction (half σ R S) (half σ H F) := by
  have h₁ := hx.smooth
  have h₂ := hy.smooth
  refine ⟨contDiff_const.mul (h₁.add (contDiff_const.mul h₂)),?_,?_,?_⟩
  · intro t ht
    have h₃ : ContDiffAt ℝ (2:ℕ) (fun x => σ * F x) t := contDiffAt_const.mul h₂.contDiffAt
    unfold Repulsive.half
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_add h₁.contDiffAt h₃,
      iteratedDeriv_const_mul_field,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have he := abs_add_le (iteratedDeriv 2 H t) (σ*iteratedDeriv 2 F t)
    rw [abs_mul,hσ,one_mul] at he
    linarith only [he,hx.curvature t ht,hy.curvature t ht]
  · intro n hn
    exact half_jets σ (h₁.differentiable (by norm_num) _) (h₂.differentiable (by norm_num) _)
      (hx.finite n hn) (hy.finite n hn)
  · rw [← half_add]
    intro n hn
    exact half_jets σ ((hr.add h₁).diff hn) ((hs.add h₂).diff hn)
      (hx.exactZeros n hn) (hy.exactZeros n hn)

end Vortex.Repulsive
end
