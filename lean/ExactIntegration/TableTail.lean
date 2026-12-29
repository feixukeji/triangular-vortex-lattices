import ExactIntegration.SquareNumerics

/-!
# High-precision shell sums for Table 1

Enumerate all shells below 14. For every omitted shell the total
multiplicity is bounded by 4n², and either lattice has squared radius
at most 2n. This gives a common absolute truncation error below 3·10⁻¹⁵
for the Gaussian, the zero-thickness multiplier, and all normalized
positive-thickness multipliers.
-/

noncomputable section
open SQ SQ.Torus Real Set
namespace Vortex.SingleTable
open SquareBounds SquareBounds.Shape

private def coords : (ℤ × ℤ) ≃ Label where
  toFun p := ![p.1,p.2]
  invFun k := (k 0,k 1)
  left_inv _ := rfl
  right_inv k := by funext i; fin_cases i <;> rfl

private def grid : Finset (ℤ × ℤ) :=
  Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4

private def sites (B : Shape) := (grid.filter (fun p => index B p < 14)).image coords

private theorem mem_sites (B : Shape) (k : Label) :
    k ∈ sites B ↔ site B k < 14 := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2
  · intro h
    obtain ⟨hi,hj⟩ := coordinate_bound B k
    have hv : (site B k : ℤ) ≤ 13 := by omega
    have hg : (k 0,k 1) ∈ grid := by
      simp only [grid,Finset.mem_product,Finset.mem_Icc]
      constructor <;> constructor <;> nlinarith
    exact Finset.mem_image.mpr ⟨(k 0,k 1),Finset.mem_filter.mpr ⟨hg,h⟩,coords.apply_symm_apply k⟩

private def mult (B : Shape) (n : ℕ) : ℕ :=
  match B with
  | square => if n = 0 then 1 else if n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 9 then 4
    else if n = 5 ∨ n = 10 ∨ n = 13 then 8 else 0
  | triangle => if n = 0 then 1 else if n = 1 ∨ n = 3 ∨ n = 4 ∨ n = 9 ∨ n = 12 then 6
    else if n = 7 ∨ n = 13 then 12 else 0

set_option maxHeartbeats 4000000 in
private theorem grid_count (B : Shape) (n : Fin 14) :
    ((grid.filter (fun p => index B p < 14)).filter (fun p => index B p = n.val)).card =
      mult B n.val := by
  cases B <;> fin_cases n <;> decide +kernel

private theorem sites_count (B : Shape) {n : ℕ} (hn : n < 14) :
    ((sites B).filter (fun k => site B k = n)).card = mult B n := by
  rw [sites,Finset.filter_image,Finset.card_image_of_injective _ coords.injective]
  exact grid_count B ⟨n,hn⟩

private def mainSum (B : Shape) (f : ℝ → ℝ) :=
  ∑ n ∈ Finset.range 14, (mult B n : ℝ) * (f (step B * n) * base B ^ n)

private theorem sum_early (B : Shape) (f : ℝ → ℝ) :
    ∑ k ∈ sites B, f (sk (cell B) k) * G 1 (sk (cell B) k) = mainSum B f := by
  have hi : ∀ k ∈ sites B, site B k ∈ Finset.range 14 :=
    fun k hk => Finset.mem_range.mpr ((mem_sites B k).mp hk)
  rw [← Finset.sum_fiberwise_of_maps_to hi]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← sites_count B (Finset.mem_range.mp hn),← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [site_G,sk_site,(Finset.mem_filter.mp hk).2]

private def major (n : ℕ) : ℝ :=
  if 14 ≤ n then 0.0000000000000025 * 0.1^(n-14) else 0

private theorem major_sum : HasSum major (0.0000000000000025 / 0.9) := by
  have hg : HasSum (fun n => major (n+14)) (0.0000000000000025 / 0.9) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.1)
      (by norm_num)).mul_left 0.0000000000000025
    convert h using 1
    · ext n; simp [major]
    · norm_num
  have hs := (summable_nat_add_iff 14).mp hg.summable
  refine hs.hasSum_iff.mpr ?_
  rw [← hs.sum_add_tsum_nat_add 14,hg.tsum_eq]
  norm_num [Finset.sum_range_succ,major]

private theorem shell_bound (B : Shape) {n : ℕ} (hn : 14 ≤ n) :
    4 * (n:ℝ)^2 * ((1+2*n) * base B ^ n) ≤ major n := by
  have h := pow_le_pow_left₀ (base_pos B).le (base_le B) n
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (by positivity)) (by positivity)) ?_
  simp only [major, hn, ↓reduceIte]
  clear h
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (14:ℝ) ≤ n := by exact_mod_cast hn
    have hp : ((n:ℝ)+1)^2 * (1+2*((n:ℝ)+1)) ≤ 2*(n:ℝ)^2 * (1+2*(n:ℝ)) := by
      nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show 0 ≤ (n:ℝ)-14 by linarith)]
    rw [Nat.cast_succ,show n+1-14=n-14+1 by omega,pow_succ (0.1:ℝ),pow_succ (0.044:ℝ)]
    linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ (0.044:ℝ)^n by positivity),
      show 0 ≤ (n:ℝ)^2 * (1+2*(n:ℝ)) * 0.044^n by positivity]

private theorem sum_late (B : Shape) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ x → f x ≤ 1+x) (u : Finset Label) (hu : ∀ k ∈ u, 14 ≤ site B k) :
    ∑ k ∈ u, f (sk (cell B) k) * G 1 (sk (cell B) k) ≤ 0.000000000000003 := by
  have hi : ∀ k ∈ u, site B k ∈ u.image (site B) := fun _ hk => Finset.mem_image_of_mem _ hk
  rw [← Finset.sum_fiberwise_of_maps_to hi]
  apply le_trans (b := ∑ n ∈ u.image (site B), major n)
  · refine Finset.sum_le_sum ?_
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    let n := site B j
    let w := u.filter fun k => site B k = n
    have h₁₄ : 14 ≤ n := hu j hj
    have he : ∀ k ∈ w, site B k = n := fun k hk => (Finset.mem_filter.mp hk).2
    have hp := base_pos B
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (card_bound B w (by omega) he)
      (show 0 ≤ (1+2*(n:ℝ)) * base B ^ n by positivity)).trans (shell_bound B h₁₄))
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk => ?_
    have hx := hf _ (sk_nonneg (cell B) k)
    have hd : step B ≤ 2 := by
      cases B
      · norm_num [step]
      · rw [step]; linarith [d_enclosure.2]
    rw [site_G,he k hk]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine hx.trans (add_le_add le_rfl ?_)
    rw [sk_site,he k hk]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  · refine le_trans (major_sum.summable.sum_le_tsum _ ?_) ?_
    · intro n _
      unfold major
      split <;> positivity
    · rw [major_sum.tsum_eq]; norm_num

def Bounded (f : ℝ → ℝ) := ∀ x, 0 ≤ x → 0 ≤ f x ∧ f x ≤ 1+x

def sumG (B : Shape) (f : ℝ → ℝ) := theta (cell B) (fun x => f x * G 1 x)

private theorem main_enclosure (B : Shape) {f : ℝ → ℝ} (hf : Bounded f) :
    mainSum B f ≤ sumG B f ∧ sumG B f ≤ mainSum B f + 0.000000000000003 := by
  let g := fun k => f (sk (cell B) k) * G 1 (sk (cell B) k)
  have hg (k : Label) : 0 ≤ g k := mul_nonneg (hf _ (sk_nonneg _ _)).1 (G_pos _ _).le
  have hs (u : Finset Label) : ∑ k ∈ u, g k ≤ mainSum B f + 0.000000000000003 := by
    rw [← Finset.sum_sdiff (show u ∩ sites B ⊆ u from Finset.inter_subset_left),
      Finset.sdiff_inter_self_left,add_comm,← sum_early]
    refine add_le_add ?_ (sum_late B f (fun _ hx => (hf _ hx).2) _ ?_)
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun k _ _ => hg k)
    · intro k hk
      exact le_of_not_gt (fun h => (Finset.mem_sdiff.mp hk).2 ((mem_sites B k).mpr h))
  have hsum : Summable g := summable_of_sum_le hg hs
  refine ⟨?_,hsum.tsum_le_of_sum_le hs⟩
  rw [← sum_early]
  exact hsum.sum_le_tsum _ (fun k _ => hg k)

def sqHead (q s₁ s₂ s₄ s₅ s₈ s₉ s₁₀ s₁₃ : ℝ) :=
  4*(s₁*q) + 4*(s₂*q^2) + 4*(s₄*q^4) + 8*(s₅*q^5) +
    4*(s₈*q^8) + 4*(s₉*q^9) + 8*(s₁₀*q^10) + 8*(s₁₃*q^13)

def triHead (q t₁ t₃ t₄ t₇ t₉ t₁₂ t₁₃ : ℝ) :=
  6*(t₁*q) + 6*(t₃*q^3) + 6*(t₄*q^4) + 12*(t₇*q^7) +
    6*(t₉*q^9) + 6*(t₁₂*q^12) + 12*(t₁₃*q^13)

theorem sq_enclosure {f : ℝ → ℝ} (hf : Bounded f) :
    let z := sqHead (base square) (f 1) (f 2) (f 4) (f 5) (f 8) (f 9) (f 10) (f 13)
    f 0 + z ≤ sumG square f ∧ sumG square f ≤ f 0 + z + 0.000000000000003 := by
  have he : mainSum square f =
      f 0 + sqHead (base square) (f 1) (f 2) (f 4) (f 5) (f 8) (f 9) (f 10) (f 13) := by
    norm_num [mainSum,Finset.sum_range_succ,mult,step,sqHead]
    ring
  simpa only [he] using main_enclosure square hf

theorem tri_enclosure {f : ℝ → ℝ} (hf : Bounded f) :
    let z := triHead (base triangle) (f d) (f (d*3)) (f (d*4)) (f (d*7))
      (f (d*9)) (f (d*12)) (f (d*13))
    f 0 + z ≤ sumG triangle f ∧ sumG triangle f ≤ f 0 + z + 0.000000000000003 := by
  have he : mainSum triangle f = f 0 + triHead (base triangle) (f d) (f (d*3))
      (f (d*4)) (f (d*7)) (f (d*9)) (f (d*12)) (f (d*13)) := by
    norm_num [mainSum,Finset.sum_range_succ,mult,step,triHead]
    ring
  simpa only [he] using main_enclosure triangle hf

end Vortex.SingleTable
