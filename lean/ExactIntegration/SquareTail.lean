import ExactIntegration.SquareNumerics

/-!
# Signed tail estimate for the second critical thickness

We retain the shells of indices 7, 8 and 9 in the error estimate and
bound every later shell by 4 n² times the Gaussian base to the n-th
power. This controls both signs of any multiplier bounded by two thirds.
-/

noncomputable section
open SQ SQ.Torus Real Filter
open scoped Topology
namespace Vortex.SquareBounds
open Shape

private def smallCount (B : Shape) (n : ℕ) : ℕ :=
  match B with
  | square => if n = 8 ∨ n = 9 then 4 else 0
  | triangle => if n = 7 then 12 else if n = 9 then 6 else 0

set_option maxHeartbeats 800000 in
private theorem count789 (B : Shape) (j : Fin 3) :
    (box.filter (fun p => index B p = j.val+7)).card = smallCount B (j.val+7) := by
  cases B <;> fin_cases j <;> decide +kernel

private theorem count789_bound (B : Shape) {n : ℕ} (hn : 7 ≤ n) (hn' : n < 10)
    (u : Finset Label) (hu : ∀ k ∈ u, site B k = n) : u.card ≤ smallCount B n := by
  have he := count789 B ⟨n-7,by omega⟩
  simp only [Nat.sub_add_cancel hn] at he
  rw [← he]
  apply Finset.card_le_card_of_injOn (fun k => (k 0, k 1))
  · intro k hk
    have hi := coordinate_bound B k
    rw [hu k hk] at hi
    have h₉ : (n:ℤ) ≤ 9 := by omega
    refine Finset.mem_filter.mpr ⟨?_,hu k hk⟩
    simp only [box,Finset.mem_product,Finset.mem_Icc]
    constructor <;> constructor <;> nlinarith [hi.1,hi.2]
  · intro i _ j _ heq
    simp only [Prod.mk.injEq] at heq
    funext a
    fin_cases a
    · exact heq.1
    · exact heq.2

private def bound (B : Shape) (n : ℕ) : ℝ :=
  if 10 ≤ n then 0.000000000011 * 0.1^(n-10) else smallCount B n * base B ^ n

private def boundSum (B : Shape) :=
  (∑ n ∈ Finset.range 10, bound B n) + 0.000000000011 / 0.9

private theorem hasSum_bound (B : Shape) : HasSum (bound B) (boundSum B) := by
  have hg : HasSum (fun n => bound B (n+10)) (0.000000000011 / 0.9) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.1)
      (by norm_num)).mul_left 0.000000000011
    convert h using 1
    · ext n; simp [bound]
    · norm_num
  have hs := (summable_nat_add_iff 10).mp hg.summable
  refine hs.hasSum_iff.mpr ?_
  rw [← hs.sum_add_tsum_nat_add 10,hg.tsum_eq]
  rfl

def tailError : Shape → ℝ
  | square => 0.00000000005
  | triangle => 0.00000000009

private theorem boundSum_estimate (B : Shape) : 2/3 * boundSum B ≤ tailError B := by
  have hp := base_pos B
  cases B
  · have hh := square_base.2
    norm_num [boundSum,bound,smallCount,Finset.sum_range_succ,tailError]
    linarith [pow_le_pow_left₀ hp.le hh 8,pow_le_pow_left₀ hp.le hh 9]
  · have hh := triangle_base.2
    norm_num [boundSum,bound,smallCount,Finset.sum_range_succ,tailError]
    linarith [pow_le_pow_left₀ hp.le hh 7,pow_le_pow_left₀ hp.le hh 9]

private theorem bound_large (B : Shape) {n : ℕ} (hn : 10 ≤ n) :
    4 * (n:ℝ)^2 * base B ^ n ≤ bound B n := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (base_pos B).le (base_le B) _) (by positivity)) ?_
  simp only [bound, hn, ↓reduceIte]
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
    have hpow : ((n:ℝ)+1)^2 ≤ 2*(n:ℝ)^2 := by nlinarith
    rw [Nat.cast_succ, show n+1-10=n-10+1 by omega, pow_succ (0.1:ℝ), pow_succ (0.044:ℝ)]
    linarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ (0.044:ℝ)^n by positivity),
      show 0 ≤ (n:ℝ)^2 * 0.044^n by positivity]

private theorem bound_shell (B : Shape) {n : ℕ} (hn : 7 ≤ n)
    (u : Finset Label) (hu : ∀ k ∈ u, site B k = n) :
    ∑ k ∈ u, G 1 (sk (cell B) k) ≤ bound B n := by
  have he : ∑ k ∈ u, G 1 (sk (cell B) k) = u.card * base B ^ n := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun k hk => by rw [site_G,hu k hk]
  rw [he]
  have h := pow_nonneg (base_pos B).le n
  rcases le_or_gt 10 n with h₁₀ | h₁₀
  · exact (mul_le_mul_of_nonneg_right (card_bound B u hn hu) h).trans (bound_large B h₁₀)
  simp only [bound,not_le.mpr h₁₀,↓reduceIte]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count789_bound B hn h₁₀ u hu)) h

private theorem bound_tail (B : Shape) (u : Finset Label) (hu : ∀ k ∈ u, 7 ≤ site B k) :
    ∑ k ∈ u, G 1 (sk (cell B) k) ≤ boundSum B := by
  have hi : ∀ k ∈ u, site B k ∈ u.image (site B) := fun _ hk => Finset.mem_image_of_mem _ hk
  rw [← Finset.sum_fiberwise_of_maps_to hi, ← (hasSum_bound B).tsum_eq]
  refine le_trans ?_ ((hasSum_bound B).summable.sum_le_tsum (u.image (site B)) ?_)
  · refine Finset.sum_le_sum ?_
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    exact bound_shell B (hu j hj) _ (fun _ hk => (Finset.mem_filter.mp hk).2)
  · intro n _
    have hp := base_pos B
    unfold bound
    split <;> positivity

theorem signed_envelope (B : Shape) (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → |f t| ≤ 2/3) :
    |theta (cell B) (fun x => f (beta*x) * G 1 x) - headSum B f| ≤ tailError B := by
  let g := fun k => f (beta * sk (cell B) k) * G 1 (sk (cell B) k)
  have hg (k : Label) : |g k| ≤ 2/3 * G 1 (sk (cell B) k) := by
    rw [show g k = _ from rfl,abs_mul,abs_of_pos (G_pos _ _)]
    exact mul_le_mul_of_nonneg_right (hf _ (mul_nonneg beta_pos.le (sk_nonneg _ _))) (G_pos _ _).le
  have hs : Summable g := Summable.of_norm_bounded ((summable_G _ one_pos).mul_left (2/3))
    (fun k => by rw [Real.norm_eq_abs]; exact hg k)
  have ht : Tendsto (fun u : Finset Label => ∑ k ∈ u, g k) atTop (𝓝 (∑' k, g k)) := hs.hasSum
  rw [← prefix_sum]
  apply le_of_tendsto ((ht.sub_const (∑ k ∈ prefixSites B,g k)).abs)
  filter_upwards [eventually_ge_atTop (prefixSites B)] with u hu
  rw [← Finset.sum_sdiff_eq_sub hu]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun k _ => hg k)).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (bound_tail B _ ?_) (by norm_num)).trans (boundSum_estimate B)
  intro k hk
  exact le_of_not_gt (fun h => (Finset.mem_sdiff.mp hk).2 ((mem_prefixSites B k).mpr h))

end Vortex.SquareBounds

