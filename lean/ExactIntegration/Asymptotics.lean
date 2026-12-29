import ExactIntegration.MomentExpansion
import ExactIntegration.Scattering

/-!
# Two-term large-thickness expansions

The coefficient is expressed using the actual right derivative of each
profile at zero. The error in the normalized threshold is O(a⁻⁴), and
the relative gap of the two thresholds is O(a⁻²).
-/

noncomputable section
open Real Set Filter Topology Asymptotics
open TriangularVortexLattices
namespace Vortex

open SquareBounds

def slopeFactor (f : ℝ → ℝ) : ℝ := beta * (1 - derivWithin f (Ici 0) 0) / 2

private theorem response_scaled {f : ℝ → ℝ} {d L : ℝ} (h : QuadraticAtZero f d L)
    {a B : ℝ} (ha : 0 < a) (he : Eval a f B⁻¹) :
    |a^4 * (√π * a / B - 1) + slopeFactor f * a^2| ≤ (1 + |d| * 2 + L) * beta^2 := by
  have hi := h.response_bound ha he
  dsimp only at hi
  rw [mul_pow,R_sq zero_le_one] at hi
  rw [slopeFactor,h.hasDeriv.derivWithin (uniqueDiffWithinAt_Ici _),div_eq_mul_inv (√π*a)]
  have hb := beta_pos
  have hm := mul_le_mul_of_nonneg_right hi (sq_nonneg beta)
  rw [← abs_of_nonneg (sq_nonneg beta),← abs_mul] at hm
  convert hm using 1
  · congr 1
    field_simp
  · rw [abs_of_nonneg (sq_nonneg beta)]

private theorem first_order_bound {a q e c : ℝ} (ha : 1 ≤ a)
    (h : |a^4 * (q-1) + e*a^2| ≤ c) : |a^2 * (q-1)| ≤ c + |e| := by
  have ha' : 1 ≤ a^2 := by nlinarith
  have he : |a^2 * (q-1) + e| ≤ c := by
    refine le_trans (le_mul_of_one_le_left (abs_nonneg _) ha') ?_
    rw [← abs_of_nonneg (sq_nonneg a),← abs_mul]
    convert h using 1
    congr 1
    simp only [abs_of_nonneg (sq_nonneg a)]
    ring
  simpa only [add_sub_cancel_right] using (abs_sub _ e).trans (add_le_add_left he |e|)

private theorem reciprocal_bound {a q e c : ℝ} (ha : 1 ≤ a) (hq : 1/2 < q)
    (h : |a^4 * (q-1) + e*a^2| ≤ c) :
    |q⁻¹ - 1 - e/a^2| ≤ 2 * (c + |e| * (c + |e|)) * |1 / a^4| := by
  have ha' : 0 < a := by linarith
  have hq' : 0 < q := by linarith
  have hs : |-(a^4 * (q-1) + e*a^2) - e * (a^2 * (q-1))| ≤ c + |e| * (c + |e|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg,abs_mul]
    exact add_le_add h (mul_le_mul_of_nonneg_left (first_order_bound ha h) (abs_nonneg _))
  have he : q⁻¹ - 1 - e/a^2 =
      ((-(a^4 * (q-1) + e*a^2) - e * (a^2 * (q-1))) / q) * (1/a^4) := by
    field_simp
    ring
  rw [he,abs_mul,abs_div,abs_of_pos hq']
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ hq',mul_comm 2,mul_assoc]
  exact hs.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hs) (by linarith))

private theorem expansion {f B : ℝ → ℝ} {d L : ℝ} (h : QuadraticAtZero f d L)
    (he : ∀ a, 0 ≤ a → Eval a f (B a)⁻¹)
    (hl : Tendsto (fun a => √π * a / B a) atTop (𝓝 1)) :
    (fun a => B a / (√π * a) - 1 - slopeFactor f / a^2) =O[atTop]
      (fun a => 1 / a^4) := by
  let c := (1 + |d| * 2 + L) * beta^2
  exact IsBigO.of_bound (2 * (c + |slopeFactor f| * (c + |slopeFactor f|))) (by
    filter_upwards [eventually_ge_atTop (1:ℝ),hl.eventually
      (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with a ha hq
    have ha' := zero_lt_one.trans_le ha
    simpa only [inv_div,Real.norm_eq_abs] using
      reciprocal_bound ha hq (response_scaled h ha' (he a ha'.le)))

private theorem eval_C_profile (a : ℝ) (ha : 0 ≤ a) : Eval a (C v) (b₁ a)⁻¹ :=
  ⟨(integral_C_moments ha one_pos).1,by rw [b₁,inv_inv]⟩

theorem b₁_expansion :
    (fun a => b₁ a / (√π * a) - 1 - slopeFactor (C v) / a^2) =O[atTop]
      (fun a => 1 / a^4) :=
  expansion C_quadratic eval_C_profile tendsto_b₁Ratio

theorem b₂_expansion :
    (fun a => b₂ a / (√π * a) - 1 - slopeFactor HΔ / a^2) =O[atTop]
      (fun a => 1 / a^4) :=
  expansion HΔ_quadratic (fun _ ha => eval_HΔ ha) tendsto_b₂Ratio

private theorem bounded_first_order {f B : ℝ → ℝ} {d L : ℝ} (h : QuadraticAtZero f d L)
    (he : ∀ a, 0 ≤ a → Eval a f (B a)⁻¹) :
    ∃ c, ∀ a : ℝ, 1 ≤ a → |a^2 * (√π * a / B a - 1)| ≤ c := by
  refine ⟨(1 + |d| * 2 + L) * beta^2 + |slopeFactor f|,fun a ha =>
    first_order_bound ha (response_scaled h (zero_lt_one.trans_le ha)
      (he a (zero_le_one.trans ha)))⟩

theorem relative_gap_asymptotic :
    (fun a => 1 - b₁ a / b₂ a) =O[atTop] (fun a => 1 / a^2) := by
  obtain ⟨c,hc⟩ := bounded_first_order C_quadratic eval_C_profile
  obtain ⟨k,hk⟩ := bounded_first_order HΔ_quadratic (B := b₂) (fun _ ha => eval_HΔ ha)
  apply IsBigO.of_bound ((c+k)*2)
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_b₁Ratio.eventually
    (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with a ha hq
  have ha' := zero_lt_one.trans_le ha
  have hb := b₁_pos ha'.le
  have hb' := b₂_pos ha'.le
  have h₁ : 1/2 < √π * a / b₁ a := hq
  have h₂ : 0 < √π * a / b₁ a := by positivity
  have h : |a^2 * (√π * a / b₁ a - 1) - a^2 * (√π * a / b₂ a - 1)| ≤ c+k :=
    (abs_sub _ _).trans (add_le_add (hc a ha) (hk a ha))
  have he : 1 - b₁ a / b₂ a =
      ((a^2 * (√π * a / b₁ a - 1) - a^2 * (√π * a / b₂ a - 1)) /
        (√π * a / b₁ a)) * (1 / a^2) := by field_simp; ring
  rw [Real.norm_eq_abs,Real.norm_eq_abs,he,abs_mul,abs_div,abs_of_pos h₂]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ h₂,mul_assoc]
  exact h.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h) (by linarith))

end Vortex
