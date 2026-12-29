import ExactEnergy.GeneratedDecay
import ExactEnergy.RepulsiveCases

/-! # Real radial Schwartz witnesses in the normalized variable t = β|ξ|² -/

open SQ TriangularVortexLattices TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real

namespace Vortex.Repulsive
noncomputable section

def ScalarInequality (Y : ℝ → ℝ) (ℓ : ℝ) : Prop :=
  ∃ (R : RadialPair) (S : ℝ → ℝ), SchwartzRadial R ∧ AtNodes S ∧
    ∀ x, corrected (profile Y) ℓ R x = restore S x

def DualInequality (d : ℝ) (Y : ℝ → ℝ) : Prop :=
  ∃ (a : ℝ) (R : RadialPair) (S₁ S₂ : ℝ → ℝ), SchwartzRadial R ∧ 0 < a ∧ a ≤ cap d ∧
    AtNodes S₁ ∧ AtNodes S₂ ∧
    (∀ x, a * (multiProfile d Y x - R.f x) = restore S₁ x) ∧
    (∀ x, a * R.g x = restore S₂ x)

variable {Im : FiniteInverse (-1)} {Ip : FiniteInverse 1} {Y : ℝ → ℝ} {ℓ d : ℝ}

theorem ScalarChecks.inequality (h : ScalarChecks Im Y ℓ) (hy : AtPositiveNodes Y)
    (hr : Far.ControlledTarget (Far.singleTarget Y ℓ)) : ScalarInequality Y ℓ := by
  obtain ⟨a,c,d,hb⟩ := h
  obtain ⟨X,hx,hg⟩ := hb.margin (scalar_nodes hy ℓ) hr
  obtain ⟨R,hgR,hR⟩ := hx.pair
  refine ⟨R,_,hgR.schwartz,hg.atNodes,fun x => ?_⟩
  rw [restore_add,Far.singleTarget_restore,hR,corrected]
  ring

theorem SingleChecks.inequalities (h : SingleChecks Im) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    ScalarInequality (U s) 0 ∧ ∃ ℓ, 0 ≤ ℓ ∧ ScalarInequality (W s) ℓ := by
  obtain ⟨ℓ,hl,hu,hw⟩ := h.W_test s hs ht
  exact ⟨(h.U_test s hs ht).inequality
      (fun _ hn => (Far.rational_jets hs.le ht.le (one_le_node hn)).1.smooth)
      (Far.single_profiles hs.le ht.le le_rfl zero_le_one).1,
    ℓ,hl,hw.inequality
      (fun _ hn => (Far.rational_jets hs.le ht.le (one_le_node hn)).2.1.smooth)
      (Far.single_profiles hs.le ht.le hl hu).2⟩

theorem Certificate.inequality (h : Certificate d Y) : DualInequality d Y := by
  obtain ⟨a,R,S₁,S₂,hR,h⟩ := h
  exact ⟨a,R,S₁,S₂,hR.schwartz,h⟩

theorem MultiChecks.inequalities (h : MultiChecks Im Ip)
    (hd : d = 3 ∨ d = 4 ∨ d = 7 ∨ 9 ≤ d) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    DualInequality d (TPlus s) ∧ DualInequality d (TMinus s) := by
  have hh : Both d := by
    rcases hd with rfl|rfl|rfl|h₉
    · exact (h.three.problem (by norm_num) (by norm_num)).both (by norm_num)
    · exact (h.four.problem (by norm_num) (by norm_num)).both (by norm_num)
    · exact (h.seven.problem (by norm_num) (by norm_num)).both (by norm_num)
    · exact both_large Im Ip h.left.envelope h.right.envelope h₉
  exact ⟨(hh s hs ht).1.inequality,(hh s hs ht).2.inequality⟩

end
end Vortex.Repulsive
