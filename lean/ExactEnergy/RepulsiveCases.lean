import ExactEnergy.RepulsiveChecks
import ExactEnergy.StrictAttraction

/-!
# All finite test families and their consequences for the physical energy

Three pairs of small-K rational tests and two parameter-free endpoint
tests cover all admissible K. The two scalar tests feed both the
repulsive and attractive classifications.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

open SQ.Torus Filter

variable {Im : FiniteInverse (-1)} {Ip : FiniteInverse 1} {d s u : ℝ} {K : ℕ}

lemma envelope_at_first (u : ℝ) :
    envelope u =ᶠ[nhds (1:ℝ)] fun t => nodeQ 1 * (u-(t-1)+5*(t-1)^2) := by
  apply Filter.eventuallyEq_of_mem
    (Ioo_mem_nhds (by norm_num : (3:ℝ)/4 < 1) (by norm_num : (1:ℝ) < 27/25))
  intro t ht
  simp only [envelope,show t ≤ 2 by linarith [ht.2],show ¬ t-1 ≤ -1/4 by linarith [ht.1],
    show t-1 ≤ 2/25 by linarith [ht.2],ite_true,ite_false]

lemma envelope_after_two (u : ℝ) {t : ℝ} (ht : 2 < t) :
    envelope u =ᶠ[nhds t] fun _ => 0 :=
  Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun x hx => by
    simp [envelope,not_le.mpr (show 2 < x from hx)]

lemma envelope_nodes (u : ℝ) : AtPositiveNodes (envelope u) := by
  intro n hn
  rcases node_cases hn with rfl|h
  · rw [Int.cast_one]
    exact (show ContDiffAt ℝ 2 (fun t => nodeQ 1 * (u-(t-1)+5*(t-1)^2)) 1 by fun_prop)
      |>.congr_of_eventuallyEq (envelope_at_first u)
  · have hn' : (3:ℝ) ≤ n := by exact_mod_cast h
    exact contDiffAt_const.congr_of_eventuallyEq (envelope_after_two u (by linarith))

theorem envelope_controlled (u : ℝ) : Far.ControlledTarget (envelope u) := by
  intro t ht
  have he := envelope_after_two u (show 2 < t by linarith)
  refine ⟨contDiffAt_const.congr_of_eventuallyEq he,fun k hk => ?_⟩
  rw [he.iteratedDeriv_eq k]
  exact ((Far.Jet.constant 0 t).bound k hk).trans (by rw [abs_zero]; positivity)

theorem envelope_jets (u : ℝ) :
    envelope u 1 = nodeQ 1 * u ∧ deriv (envelope u) 1 = -nodeQ 1 ∧
    ∀ n ∈ nodes, 3 ≤ n → envelope u n = 0 ∧ deriv (envelope u) n = 0 := by
  have h := envelope_at_first u
  refine ⟨by rw [h.eq_of_nhds]; ring,?_,?_⟩
  · have hi := (hasDerivAt_id' (1:ℝ)).sub_const 1
    rw [h.deriv_eq]
    refine (((hi.const_sub u).add ((hi.pow 2).const_mul 5)).const_mul (nodeQ 1)).deriv.trans ?_
    norm_num
  · intro n _ hn
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have he := envelope_after_two u (show (2:ℝ) < n by linarith)
    exact ⟨he.eq_of_nhds,by rw [he.deriv_eq]; simp⟩

theorem BilateralChecks.envelope (h : BilateralChecks Im Ip (envelope u) 1) :
    EnvelopeProblem u := h.margin (envelope_nodes _) (envelope_controlled _)

structure SmallChecks (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1) (d : ℝ) : Prop where
  upper : ∀ s, 0 < s → s < 1 → BilateralChecks Im Ip (target d (upperAmplitude d) (TPlus s)) 1
  lower : ∀ s, 0 < s → s < 1 →
    BilateralChecks Im Ip (target d (lowerAmplitude d) (TMinus s)) (1-20*s/(21*sigma d))

theorem SmallChecks.problem (h : SmallChecks Im Ip d) (hd : 1 ≤ d) (hd' : d ≤ 7) :
    SmallProblem d := by
  intro s hs hs'
  obtain ⟨hp,hm⟩ := Far.bilateral_profiles hs.le hs'.le hd hd'
  have hx : AtPositiveNodes (TPlus s) :=
    fun _ hn => (Far.rational_jets hs.le hs'.le (one_le_node hn)).2.2.1.smooth
  have hy : AtPositiveNodes (TMinus s) :=
    fun _ hn => (Far.rational_jets hs.le hs'.le (one_le_node hn)).2.2.2.smooth
  obtain ⟨X,Y,h₁,h₂,h₃⟩ := (h.upper s hs hs').margin (target_nodes _ _ hx) hp
  obtain ⟨Z,W,h₄,h₅,h₆⟩ := (h.lower s hs hs').margin (target_nodes _ _ hy) hm
  exact ⟨⟨X,Y,h₁,h₂.atNodes,h₃.atNodes⟩,⟨Z,W,h₄,h₅.atNodes,h₆.atNodes⟩⟩

structure MultiChecks (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1) : Prop where
  three : SmallChecks Im Ip 3
  four : SmallChecks Im Ip 4
  seven : SmallChecks Im Ip 7
  left : BilateralChecks Im Ip (envelope 0) 1
  right : BilateralChecks Im Ip (envelope (1/30)) 1

theorem MultiChecks.both (h : MultiChecks Im Ip) (hK : 1 < K) (hn : EisensteinNorm K) :
    Both K :=
  both_of_cases Im Ip h.left.envelope h.right.envelope
    (h.three.problem (by norm_num) (by norm_num)) (h.four.problem (by norm_num) (by norm_num))
    (h.seven.problem (by norm_num) (by norm_num)) hK hn

variable {a b α : ℝ}

theorem MultiChecks.minimum (h : MultiChecks Im Ip) (h₁ : SingleChecks Im)
    (hK : 1 < K) (hn : EisensteinNorm K) (ha : 0 ≤ a)
    (hb₀ : bMinus a K ≤ b) (hb₁ : b ≤ bPlus a K) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    IsLeast (allMultiEnergies K a b α) (interEnergy K a b α) ∧
    (∀ (S : Torus) (X : Fin K → State S),
      multiEnergy a b α X = interEnergy K a b α ↔ RepulsiveConditions α X) ∧
    (∀ (S : Torus) (X : Fin K → State S),
      Interlaced X → multiEnergy a b α X = interEnergy K a b α) ∧
    ((K = 3 ∨ K = 4 ∨ K = 7) → 0 < α → α < 1 → ∀ (S : Torus) (X : Fin K → State S),
      multiEnergy a b α X = interEnergy K a b α ↔ Interlaced X) :=
  (h.both hK hn).minimum Im (by omega) hn ha hb₀ hb₁ hα hα'
    (fun u _ hs hs' => (h₁.U_gaps u hs hs').2)
    (fun u _ hs hs' => (h₁.W_gaps u hs hs').2)

open Attractive in
theorem SingleChecks.attractive (h : SingleChecks Im) (ha : 0 ≤ a) (hK : 1 < K)
    (hlo : criticalAlpha K < α) (hhi : α < 0) (hb : b ≤ threshold a K α) :
    IsLeast (allMultiEnergies K a b α) (K * cAlpha K α * theta triTorus (w a b)) ∧
      ∀ (S : Torus) (X : Fin K → State S),
        multiEnergy a b α X = K * cAlpha K α * theta triTorus (w a b) ↔
        (∀ i, Triangular (X i)) ∧ Coincident X :=
  strict_minimum_of_gaps ha hK hlo hhi hb
    (fun u _ hs hs' => (h.U_gaps u hs hs').1) (fun u _ hs hs' => (h.W_gaps u hs hs').1)

end Vortex.Repulsive
end
