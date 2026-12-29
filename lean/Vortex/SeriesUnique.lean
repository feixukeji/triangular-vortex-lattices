import Vortex.Laguerre

/-!
# Uniqueness of the spectral generating function

A one-sided interval suffices. Tannery's theorem identifies the constant
coefficient and we repeat after dividing by the parameter.
-/
noncomputable section
open SQ SQ.Torus Filter Set
open scoped Real Topology
namespace Vortex

private theorem power_constant_zero (d : ℕ → ℝ) {r : ℝ} (hr : 0 < r)
    (hd : ∀ t : ℝ, 0 < t → t < r → HasSum (fun j => d j * t^j) 0) : d 0 = 0 := by
  have hs := (hd (r/2) (by positivity) (by linarith)).summable.norm
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (r/2) := Ioo_mem_nhdsGT (by positivity)
  have hl : Tendsto (fun t => ∑' j, d j * t^j) (𝓝[>] (0:ℝ)) (𝓝 (∑' j, d j * (0:ℝ)^j)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun t j => d j * t^j) hs ?_ ?_
    · exact fun j => tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.pow j))
    filter_upwards [he] with t ht j
    simp only [norm_mul, norm_pow, Real.norm_of_nonneg ht.1.le,
      Real.norm_of_nonneg (half_pos hr).le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le j) (norm_nonneg _)
  have hz : Tendsto (fun t => ∑' j, d j * t^j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with t ht
    exact (hd _ ht.1 (ht.2.trans (by linarith))).tsum_eq.symm
  have e := tendsto_nhds_unique hl hz
  rw [tsum_eq_single 0 (fun j hj => by simp [zero_pow hj]), pow_zero, mul_one] at e
  exact e

theorem power_series_unique {r : ℝ} (hr : 0 < r) {f g : ℕ → ℝ}
    (h : ∀ t : ℝ, 0 < t → t < r →
      ∃ a : ℝ, HasSum (fun j => f j * t^j) a ∧ HasSum (fun j => g j * t^j) a) :
    f = g := by
  let d := fun j => f j - g j
  have hs (m : ℕ) : ∀ t : ℝ, 0 < t → t < r → HasSum (fun j => d (j+m) * t^j) 0 := by
    induction m with
    | zero =>
      intro t ht ht'
      obtain ⟨a,hf,hg⟩ := h t ht ht'
      simpa only [d, Nat.add_zero, sub_mul, sub_self] using hf.sub hg
    | succ m ih =>
      have hz : d m = 0 := by simpa using power_constant_zero (fun j => d (j+m)) hr ih
      intro t ht ht'
      have hs := (hasSum_nat_add_iff' 1).mpr (ih t ht ht')
      simp only [Finset.sum_range_one, zero_add, hz, zero_mul, sub_zero] at hs
      have hm := hs.mul_right t⁻¹
      rw [zero_mul] at hm
      refine hm.congr_fun fun j => ?_
      rw [pow_succ, ← mul_assoc, mul_inv_cancel_right₀ ht.ne', show j+1+m = j+Nat.succ m by omega]
  funext j
  exact sub_eq_zero.mp (show d j = 0 by
    simpa only [zero_add] using power_constant_zero (fun k => d (k+j)) hr (hs j))

/-- Identify the Laguerre series of the actual state by its Gaussian generating function. -/
theorem B_eq_of_power_series {T : Torus} (u : State T) (d : ℕ → ℝ)
    (hd : ∀ t : ℝ, 0 < t → t < 1 → HasSum (fun j => d j * t^j)
      ((1-t)⁻¹ * spectrum u (G ((1+t)/(1-t))))) : B u = d := by
  refine power_series_unique (by norm_num : (0:ℝ) < 1/3) ?_
  intro t ht ht'
  exact ⟨_,hasSum_B u ht.le ht',hd t ht (by linarith)⟩

end Vortex
