import ExactIntegration.Square
import ExactIntegration.Comparison
import Vortex.Scaling

/-!
# Two-sided enclosures for Gaussian lattice sums

We count the shells below norm index seven by a finite computation on
integer coordinates. All remaining terms bounded by n² times the
Gaussian are covered by one geometric series.
-/

noncomputable section
open SQ SQ.Torus Real Set
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates
namespace Vortex.SquareBounds

/-- The two lattices used by the comparison. -/
inductive Shape
  | square
  | triangle
  deriving DecidableEq

open Shape

def cell : Shape → Torus
  | square => squareTorus
  | triangle => triTorus

def step : Shape → ℝ
  | square => 1
  | triangle => d

def scale : Shape → ℝ
  | square => beta
  | triangle => 1

def base (B : Shape) := exp (-(π * step B))

def index (B : Shape) (p : ℤ × ℤ) : ℕ :=
  match B with
  | square => (p.1 ^ 2 + p.2 ^ 2).toNat
  | triangle => (triNorm p.1 p.2).toNat

def site (B : Shape) (k : Label) := index B (k 0,k 1)

theorem sk_site (B : Shape) (k : Label) : sk (cell B) k = step B * site B k := by
  cases B
  · rw [cell,sk_square,step,one_mul,site,index,← Int.cast_natCast (R := ℝ),
      Int.toNat_of_nonneg (by positivity)]
    push_cast
    rfl
  · exact sk_tri k

theorem site_scale (B : Shape) (k : Label) :
    beta * sk (cell B) k = scale B * site B k := by
  rw [sk_site, ← mul_assoc]
  have he : beta * step B = scale B := by
    cases B
    · simp [step,scale]
    · change beta * (1/beta) = 1
      exact mul_one_div_cancel beta_pos.ne'
  rw [he]

theorem site_G (B : Shape) (k : Label) : G 1 (sk (cell B) k) = base B ^ site B k := by
  rw [sk_site,G,base,← exp_nat_mul]
  congr 1
  ring

theorem coordinate_bound (B : Shape) (k : Label) :
    3 * (k 0)^2 ≤ 4 * (site B k : ℤ) ∧ 3 * (k 1)^2 ≤ 4 * (site B k : ℤ) := by
  cases B
  · simp only [site,index, Int.toNat_of_nonneg (show 0 ≤ k 0 ^ 2 + k 1 ^ 2 by positivity)]
    constructor <;> nlinarith [sq_nonneg (k 0),sq_nonneg (k 1)]
  · change 3 * (k 0)^2 ≤ 4 * (shell k : ℤ) ∧ 3 * (k 1)^2 ≤ 4 * (shell k : ℤ)
    rw [shell_cast]
    exact triNorm_coord_sq_le _ _

private def pair : (ℤ × ℤ) ≃ Label where
  toFun p := ![p.1,p.2]
  invFun k := (k 0,k 1)
  left_inv _ := rfl
  right_inv k := by funext i; fin_cases i <;> rfl

def box : Finset (ℤ × ℤ) :=
  Finset.Icc (-3 : ℤ) 3 ×ˢ Finset.Icc (-3 : ℤ) 3

def prefixSites (B : Shape) := (box.filter (fun p => index B p < 7)).image pair

theorem mem_prefixSites (B : Shape) (k : Label) :
    k ∈ prefixSites B ↔ site B k < 7 := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2
  · intro h
    obtain ⟨hi,hj⟩ := coordinate_bound B k
    have hv : (site B k : ℤ) ≤ 6 := by omega
    have hbox : (k 0,k 1) ∈ box := by
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      constructor <;> constructor <;> nlinarith
    exact Finset.mem_image.mpr ⟨(k 0,k 1),Finset.mem_filter.mpr ⟨hbox,h⟩,pair.apply_symm_apply k⟩

def count (B : Shape) (n : ℕ) : ℕ :=
  match B with
  | square => if n = 0 then 1 else if n = 1 ∨ n = 2 ∨ n = 4 then 4 else if n = 5 then 8 else 0
  | triangle => if n = 0 then 1 else if n = 1 ∨ n = 3 ∨ n = 4 then 6 else 0

set_option maxHeartbeats 1000000 in
private theorem box_count (B : Shape) (n : Fin 7) :
    ((box.filter (fun p => index B p < 7)).filter (fun p => index B p = n.val)).card =
      count B n.val := by
  cases B <;> fin_cases n <;> decide +kernel

private theorem prefix_count (B : Shape) {n : ℕ} (hn : n < 7) :
    ((prefixSites B).filter (fun k => site B k = n)).card = count B n := by
  rw [prefixSites, Finset.filter_image,Finset.card_image_of_injective _ pair.injective]
  exact box_count B ⟨n,hn⟩

def headSum (B : Shape) (f : ℝ → ℝ) :=
  ∑ n ∈ Finset.range 7, (count B n : ℝ) * (f (scale B * n) * base B ^ n)

theorem prefix_sum (B : Shape) (f : ℝ → ℝ) :
    ∑ k ∈ prefixSites B, f (beta * sk (cell B) k) * G 1 (sk (cell B) k) = headSum B f := by
  have hi : ∀ k ∈ prefixSites B, site B k ∈ Finset.range 7 :=
    fun k hk => Finset.mem_range.mpr ((mem_prefixSites B k).mp hk)
  rw [← Finset.sum_fiberwise_of_maps_to hi]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← prefix_count B (Finset.mem_range.mp hn), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [site_scale,site_G,(Finset.mem_filter.mp hk).2]

theorem card_bound (B : Shape) (s : Finset Label) {n : ℕ} (hn : 7 ≤ n)
    (hs : ∀ k ∈ s, site B k = n) : (s.card:ℝ) ≤ 4 * (n:ℝ)^2 := by
  let a := Finset.Ioo (-(n:ℤ)) n
  have hcoord {i : ℤ} (hi : 3*i^2 ≤ 4*(n:ℤ)) : i ∈ a := by
    have hn' : (7 : ℤ) ≤ n := by exact_mod_cast hn
    rw [show a = _ from rfl, Finset.mem_Ioo]
    constructor
    · by_contra! h
      nlinarith [mul_nonneg (show (0:ℤ) ≤ -i-n by linarith) (show (0:ℤ) ≤ -i+n by linarith)]
    · by_contra! h
      nlinarith [mul_nonneg (show (0:ℤ) ≤ i-n by linarith) (show (0:ℤ) ≤ i+n by linarith)]
  have h : s.card ≤ (a ×ˢ a).card := by
    refine Finset.card_le_card_of_injOn pair.symm ?_ pair.symm.injective.injOn
    intro k hk
    have he := coordinate_bound B k
    rw [hs k hk] at he
    exact Finset.mem_product.mpr ⟨hcoord he.1,hcoord he.2⟩
  rw [Finset.card_product] at h
  have ha : a.card ≤ 2*n := by rw [show a = _ from rfl, Int.card_Ioo]; omega
  have h' : s.card ≤ 4 * n^2 := (h.trans (Nat.mul_le_mul ha ha)).trans (le_of_eq (by ring))
  exact_mod_cast h'

private def tailMajor (n : ℕ) : ℝ := if 7 ≤ n then 0.0000031 * 0.1 ^ (n-7) else 0

private theorem tailMajor_sum : HasSum tailMajor (0.0000031 / 0.9) := by
  have hg : HasSum (fun n => tailMajor (n+7)) (0.0000031 / 0.9) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 0.1)
      (by norm_num)).mul_left 0.0000031
    convert h using 1
    · ext n; simp [tailMajor]
    · norm_num
  have hs := (summable_nat_add_iff 7).mp hg.summable
  refine hs.hasSum_iff.mpr ?_
  rw [← hs.sum_add_tsum_nat_add 7, hg.tsum_eq]
  norm_num [Finset.sum_range_succ,tailMajor]

private theorem tailMajor_bound (B : Shape) (hb : base B ≤ 0.044) {n : ℕ} (hn : 7 ≤ n) :
    4 * (n:ℝ)^2 * ((n:ℝ)^2 * base B ^ n) ≤ tailMajor n := by
  apply le_trans (b := 4*(n:ℝ)^4 * 0.044^n)
  · have h := pow_le_pow_left₀ (show 0 ≤ base B from (exp_pos _).le) hb n
    convert mul_le_mul_of_nonneg_left h (show 0 ≤ 4*(n:ℝ)^4 by positivity) using 1
    ring
  simp only [tailMajor, hn, ↓reduceIte]
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (7:ℝ) ≤ n := by exact_mod_cast hn
    have hpow : ((n:ℝ)+1)^4 ≤ 2*(n:ℝ)^4 := by
      calc
        _ ≤ (8/7*(n:ℝ))^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [Nat.cast_succ, show n+1-7=n-7+1 by omega, pow_succ (0.1:ℝ), pow_succ (0.044:ℝ)]
    linarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ (0.044:ℝ)^n by positivity),
      show 0 ≤ (n:ℝ)^4 * 0.044^n by positivity]


private theorem tail_sum (B : Shape) (hb : base B ≤ 0.044) (f : ℝ → ℝ)
    (hf : ∀ n : ℕ, 7 ≤ n → f (scale B * n) ≤ (n:ℝ)^2)
    (u : Finset Label) (hu : ∀ k ∈ u, 7 ≤ site B k) :
    ∑ k ∈ u, f (beta * sk (cell B) k) * G 1 (sk (cell B) k) ≤ 0.0000035 := by
  have hi : ∀ k ∈ u, site B k ∈ u.image (site B) := fun k hk => Finset.mem_image_of_mem _ hk
  rw [← Finset.sum_fiberwise_of_maps_to hi]
  apply le_trans (b := ∑ n ∈ u.image (site B), tailMajor n)
  · refine Finset.sum_le_sum ?_
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    let n := site B j
    let w := u.filter fun k => site B k = n
    have h₇ : 7 ≤ n := hu j hj
    have he : ∀ k ∈ w, site B k = n := fun k hk => (Finset.mem_filter.mp hk).2
    have hp : 0 < base B := exp_pos _
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (card_bound B w h₇ he)
      (show 0 ≤ (n:ℝ)^2 * base B ^ n by positivity)).trans (tailMajor_bound B hb h₇))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [site_scale,site_G,he k hk]
    exact mul_le_mul_of_nonneg_right (hf n h₇) (by positivity)
  · refine le_trans (tailMajor_sum.summable.sum_le_tsum _ ?_) ?_
    · intro n _
      unfold tailMajor
      split <;> positivity
    · rw [tailMajor_sum.tsum_eq]; norm_num

/-- A common two-sided estimate, applicable both to the Gaussian sum and
to the rational correction term. -/
theorem envelope (B : Shape) (hb : base B ≤ 0.044) (f : ℝ → ℝ)
    (hf : ∀ n : ℕ, 7 ≤ n → f (scale B * n) ≤ (n:ℝ)^2)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) :
    Summable (fun k => f (beta * sk (cell B) k) * G 1 (sk (cell B) k)) ∧
      headSum B f ≤ theta (cell B) (fun x => f (beta * x) * G 1 x) ∧
      theta (cell B) (fun x => f (beta * x) * G 1 x) ≤ headSum B f + 0.0000035 := by
  let g := fun k => f (beta * sk (cell B) k) * G 1 (sk (cell B) k)
  have hg (k : Label) : 0 ≤ g k :=
    mul_nonneg (hp _ (mul_nonneg beta_pos.le (sk_nonneg _ _))) (G_pos _ _).le
  have hs (u : Finset Label) : ∑ k ∈ u, g k ≤ headSum B f + 0.0000035 := by
    rw [← Finset.sum_sdiff (show u ∩ prefixSites B ⊆ u from Finset.inter_subset_left),
      Finset.sdiff_inter_self_left, add_comm, ← prefix_sum]
    refine add_le_add ?_ (tail_sum B hb f hf _ ?_)
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun k _ _ => hg k)
    · intro k hk
      exact le_of_not_gt (fun h => (Finset.mem_sdiff.mp hk).2 ((mem_prefixSites B k).mpr h))
  have hsum : Summable g := summable_of_sum_le hg hs
  refine ⟨hsum, ?_, hsum.tsum_le_of_sum_le hs⟩
  rw [← prefix_sum]
  exact hsum.sum_le_tsum _ (fun k _ => hg k)

theorem head_square (f : ℝ → ℝ) : headSum square f =
    f 0 + 4 * (f beta * base square) + 4 * (f (beta*2) * base square^2)
      + 4 * (f (beta*4) * base square^4) + 8 * (f (beta*5) * base square^5) := by
  norm_num [headSum,Finset.sum_range_succ,count,scale]

theorem head_triangle (f : ℝ → ℝ) : headSum triangle f =
    f 0 + 6 * (f 1 * base triangle) + 6 * (f 3 * base triangle^3) +
      6 * (f 4 * base triangle^4) := by
  norm_num [headSum,Finset.sum_range_succ,count,scale]

end Vortex.SquareBounds
