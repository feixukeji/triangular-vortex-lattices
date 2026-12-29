import ExactCertificates.SynthesisFourier

/-!
# Interpolation of prescribed values and slopes

The data are measured in the jet coordinates of §8. The theorem gives
a smooth normalized interpolant, its physical Fourier pair, and a
uniform bound on its second derivative. The only finite-dimensional
hypothesis is a bounded inverse of the explicit 74 × 74 block.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open SQ
namespace Interpolation

open Pole

def inputNorm (v w : ℤ → ℝ) (k : ℕ) : ℝ := jetNorm k (v k) (w k)

def datum (v w : ℤ → ℝ) (m : ℤ) (b : Bool) := project (nodeJet m (v m) (w m)) b

def data (v w : ℤ → ℝ) (p : ℕ × Bool) := datum v w p.1 p.2

theorem input_sum (v w : ℤ → ℝ) (hs : Summable (inputNorm v w)) :
    HasSum (fun p => |data v w p|) (∑' k, inputNorm v w k) := by
  have he (k : ℕ) : (∑' b, |data v w (k,b)|) = inputNorm v w k := by
    rw [tsum_fintype, Fintype.sum_bool, add_comm]
    rfl
  have ht : Summable (fun p => |data v w p|) := by
    rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simp_rw [he]
    exact hs
  have hsum := ht.tsum_prod
  simp_rw [he] at hsum
  exact hsum ▸ ht.hasSum

def indexToNat (i : Index) := ((node i).toNat,kind i)

theorem node_pos (i : Index) : 0 < node i := by
  cases i with
  | inl j => exact (finite_node j.1).1
  | inr j => exact j.1.property.1.1

theorem index_injective : Function.Injective indexToNat := by
  intro i j he
  have hk : kind i = kind j := congrArg Prod.snd he
  have hn : (node i).toNat = (node j).toNat := congrArg Prod.fst he
  have hn' : node i = node j := by
    have := node_pos i
    have := node_pos j
    omega
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg Sum.inl (Prod.ext (Subtype.ext hn') hk)
  · exact (finite_ne_tail i.1 j.1 hn').elim
  · exact (finite_ne_tail j.1 i.1 hn'.symm).elim
  · exact congrArg Sum.inr (Prod.ext (Subtype.ext hn') hk)

theorem input_vectors (v w : ℤ → ℝ) (hs : Summable (inputNorm v w)) :
    ∃ (f : Coeff FinIndex) (t : Coeff TailIndex),
      (∀ i : FinIndex, f i = datum v w i.1 i.2) ∧
      (∀ i : TailIndex, t i = datum v w i.1 i.2) ∧
      ‖f‖ + ‖t‖ ≤ ∑' k, inputNorm v w k := by
  let d (i : Index) := datum v w (node i) (kind i)
  have he (i : Index) : d i = data v w (indexToNat i) := by
    simp only [d, data, indexToNat, Int.toNat_of_nonneg (node_pos i).le]
  have hv := input_sum v w hs
  have hd : Summable fun i => |d i| := by
    simp_rw [he]
    exact hv.summable.comp_injective index_injective
  let f : Coeff FinIndex := ⟨fun i => d (.inl i), Memℓp.all _⟩
  let t : Coeff TailIndex := ⟨fun i => d (.inr i), coeff_mem (hd.comp_injective Sum.inr_injective)⟩
  refine ⟨f,t,fun _ => rfl,fun _ => rfl,?_⟩
  have hj : HasSum (fun i => |d i|) (‖f‖ + ‖t‖) := HasSum.sum (coeff_norm f) (coeff_norm t)
  rw [← hj.tsum_eq, ← hv.tsum_eq]
  exact hd.tsum_le_tsum_of_inj indexToNat index_injective (fun _ _ => abs_nonneg _)
    (fun i => (congrArg abs (he i)).le) hv.summable

private theorem coordinate_injective {m : ℤ} (hm : m ∈ nodes) {v w : ℤ → ℝ} {f : ℝ → ℝ}
    (h : ∀ b, coordinate f m b = datum v w m b) :
    f m = v m ∧ deriv f m = w m := by
  have hq : 0 < nodeQ (m%36) :=
    (by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hm.2)
  have hn : Real.exp (jetRate m * m) / nodeQ (m%36) ≠ 0 := by positivity
  have hv : f m = v m := mul_left_cancel₀ hn (h false)
  have hd : deriv f m + jetShift m * f m = w m + jetShift m * v m :=
    mul_left_cancel₀ hn (h true)
  rw [hv] at hd
  exact ⟨hv, add_right_cancel hd⟩

theorem combined_restore {σ : ℝ} {a : Index → ℝ} {K : ℝ}
    (ha : HasSum (fun i => |a i|) K) (s : ℝ) :
    restore (combined σ a) s = (synthesisPair ha).f s + σ * (synthesisPair ha).g s := by
  change restore (combined σ a) s = restore (synthesis a D) s + σ * restore (synthesis a G) s
  rw [restore, restore, restore, combined, signed]
  ring

variable {σ : ℝ} (hσ : |σ| = 1) (I : FiniteInverse σ)

include hσ I in
theorem interpolate (v w : ℤ → ℝ) (hs : Summable (inputNorm v w)) :
    ∃ (P : RadialPair) (F : ℝ → ℝ),
      (∃ (a : Index → ℝ) (K : ℝ) (ha : HasSum (fun i => |a i|) K), P = synthesisPair ha) ∧
      (∀ s, restore F s = P.f s + σ * P.g s) ∧
      (∀ k : ℕ, ContDiff ℝ k F) ∧
      (∀ n ∈ nodes, F n = v n ∧ deriv F n = w n) ∧
      (∀ t : ℝ, 0 ≤ t → |iteratedDeriv 2 F t| / 2 ≤
        40145*1380000*(∑' k, inputNorm v w k)) := by
  obtain ⟨f,t,hf,ht,hn⟩ := input_vectors v w hs
  obtain ⟨x,z,h₁,h₂,h₃,_⟩ := solve hσ I f t
  have ha := join_norm x z
  refine ⟨synthesisPair ha, combined σ (join x z), ⟨_,_,ha,rfl⟩, combined_restore ha,
    combined_smooth ha σ,?_,?_⟩
  · intro m hm
    apply coordinate_injective hm
    intro b
    have hc := combined_coordinate ha σ m b
    by_cases h : m ∈ finiteNodes
    · let i : FinIndex := (⟨m,h⟩,b)
      have he := finite_action σ x z i
      rw [h₁, hf] at he
      exact hc.unique he
    · let i : TailIndex := (⟨m,hm,h⟩,b)
      have he := tail_action hσ x z i
      rw [h₂, ht] at he
      exact hc.unique he
  · intro u hu
    have h := combined_curvature ha hσ hu
    exact h.trans ((mul_le_mul_of_nonneg_left
      (h₃.trans (mul_le_mul_of_nonneg_left hn (by norm_num))) (by norm_num)).trans_eq (by ring))

end Interpolation
end
end TriangularVortexLattices.ExactCertificates
