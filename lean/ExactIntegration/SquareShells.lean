import Vortex.Spectrum
import ExactCertificates.Basic
import ExactIntegration.SquareBounds

/-!
# Square and triangular shell estimates

Finite partial sums over the triangular lattice are grouped by Eisenstein
norm. We use the elementary bound (2n−1)² on the number of sites of
norm n ≥ 3. The first shell has six sites and the second one is empty.
Together with two positive shells from the square, this gives the
uniform margin in §4.1 for the full infinite sums.
-/

noncomputable section
open SQ SQ.Torus Real
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates

namespace Vortex

/-- The square lattice of covolume one. -/
def squareTorus : Torus := unitTorus 1 Complex.I (by simp [crs])

theorem squareTorus_N : squareTorus.N = 1 := rfl

theorem sk_square (k : Label) :
    sk squareTorus k = (k 0 : ℝ)^2 + (k 1 : ℝ)^2 := by
  rw [sk, ak, squareTorus_N, Nat.cast_one, div_one]
  change ‖(k 0 : ℂ) * squareTorus.ω 0 + (k 1 : ℂ) * squareTorus.ω 1‖ ^ 2 = _
  rw [squareTorus, unitTorus_zero, unitTorus_one, mul_one, Complex.sq_norm]
  simpa using Complex.normSq_add_mul_I (k 0 : ℝ) (k 1 : ℝ)

namespace SquareBounds

def shell (k : Label) : ℕ := (triNorm (k 0) (k 1)).toNat

theorem shell_cast (k : Label) : (shell k : ℤ) = triNorm (k 0) (k 1) :=
  Int.toNat_of_nonneg (triNorm_nonneg _ _)

theorem sk_tri (k : Label) : sk triTorus k = d * shell k := by
  rw [sk, ak, triTorus_N, Nat.cast_one, div_one, norm_tri_lat_sq, d]
  have h : (shell k : ℝ) = (triNorm (k 0) (k 1) : ℝ) := by exact_mod_cast shell_cast k
  rw [h, triNorm]
  push_cast
  ring

private theorem coordinates_injective : Function.Injective (fun k : Label => (k 0, k 1)) := by
  intro i j hij
  simp only [Prod.mk.injEq] at hij
  funext a
  fin_cases a
  · exact hij.1
  · exact hij.2

private theorem first_shell_card (s : Finset Label) (hs : ∀ k ∈ s, shell k = 1) :
    s.card ≤ 6 := by
  let a := Finset.Icc (-1 : ℤ) 1
  let u := (a ×ˢ a).filter (fun p => triNorm p.1 p.2 = 1)
  have hc : u.card = 6 := by decide +revert
  rw [← hc]
  refine Finset.card_le_card_of_injOn (fun k => (k 0, k 1)) ?_ coordinates_injective.injOn
  intro k hk
  have he : triNorm (k 0) (k 1) = 1 := by rw [← shell_cast, hs k hk]; norm_num
  obtain ⟨h₀,h₁⟩ := triNorm_coord_sq_le (k 0) (k 1)
  simp only [u, a, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨?_,?_⟩,he⟩ <;> constructor <;> nlinarith

private theorem coord_lt {n : ℕ} (hn : 3 ≤ n) {i : ℤ} (hi : 3 * i^2 ≤ 4 * (n:ℤ)) :
    i ∈ Finset.Ioo (-(n:ℤ)) n := by
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  rw [Finset.mem_Ioo]
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (show (0:ℤ) ≤ -i - n by linarith) (show (0:ℤ) ≤ -i + n by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (show (0:ℤ) ≤ i - n by linarith) (show (0:ℤ) ≤ i + n by linarith)]

private theorem shell_card (s : Finset Label) {n : ℕ} (hn : 3 ≤ n)
    (hs : ∀ k ∈ s, shell k = n) : (s.card:ℝ) ≤ 4 * (n:ℝ)^2 := by
  let a := Finset.Ioo (-(n:ℤ)) n
  have h : s.card ≤ (a ×ˢ a).card := by
    refine Finset.card_le_card_of_injOn (fun k => (k 0, k 1)) ?_ coordinates_injective.injOn
    intro k hk
    have he := triNorm_coord_sq_le (k 0) (k 1)
    rw [← shell_cast,hs k hk] at he
    exact Finset.mem_product.mpr ⟨coord_lt hn he.1,coord_lt hn he.2⟩
  rw [Finset.card_product] at h
  have ha : a.card ≤ 2*n := by rw [show a = _ from rfl, Int.card_Ioo]; omega
  have h' : s.card ≤ 4 * n^2 := by
    apply h.trans
    apply (Nat.mul_le_mul ha ha).trans
    exact le_of_eq (by ring)
  exact_mod_cast h'

private theorem shell_bound (s : Finset Label) {n : ℕ} (hn : n ≠ 2)
    (hs : ∀ k ∈ s, shell k = n) {t : ℝ} (ht : π ≤ t) :
    ∑ k ∈ s, term t (sk triTorus k) ≤ majorant t n := by
  have hu : ∑ k ∈ s, term t (sk triTorus k) = (s.card:ℝ) * term t (d*n) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [sk_tri,hs k hk]
  rw [hu]
  rcases eq_or_ne n 0 with rfl | h₀
  · simp [term,majorant]
  rcases eq_or_ne n 1 with rfl | h₁
  · simp only [Nat.cast_one, mul_one, majorant, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast first_shell_card s hs)
      (term_nonneg _ d_pos.le)
  have h₃ : 3 ≤ n := by omega
  simp only [majorant,h₁,h₃,↓reduceIte]
  exact (mul_le_mul_of_nonneg_right (shell_card s h₃ hs)
    (term_nonneg _ (mul_nonneg d_pos.le (Nat.cast_nonneg _)))).trans (tail_bound ht h₃)

theorem tri_bound {t : ℝ} (ht : π ≤ t) :
    (∑' k, term t (sk triTorus k)) ≤ 6 * term t d + 0.057 / 0.9 := by
  refine Real.tsum_le_of_sum_le (fun k => term_nonneg _ (sk_nonneg _ _)) ?_
  intro s
  have hi : ∀ k ∈ s, shell k ∈ s.image shell := fun k hk => Finset.mem_image_of_mem _ hk
  rw [← Finset.sum_fiberwise_of_maps_to hi]
  rw [← (majorant_sum t).tsum_eq]
  refine le_trans ?_ ((majorant_sum t).summable.sum_le_tsum (s.image shell)
    (fun n _ => majorant_nonneg _ n))
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
  have h₂ : shell j ≠ 2 := by
    intro h
    apply two_not_shell
    exact ⟨by norm_num,j 0,j 1,by rw [← shell_cast,h]; norm_num⟩
  exact shell_bound _ h₂ (fun k hk => (Finset.mem_filter.mp hk).2) ht

theorem term_eq (σ x : ℝ) : term (π*σ) x = exp (π*σ) * (x * G σ x) := by
  rw [term, G, mul_left_comm (exp (π*σ)) x, ← exp_add]
  congr 2
  ring

theorem square_bound {σ : ℝ} (hσ : 0 < σ) :
    4 + 8 * exp (-(π*σ)) ≤ ∑' k, term (π*σ) (sk squareTorus k) := by
  let u : Finset (ℤ × ℤ) :=
    {(1,0), (-1,0), (0,1), (0,-1), (1,1), (1,-1), (-1,1), (-1,-1)}
  let f : ℤ × ℤ → Label := fun p => ![p.1,p.2]
  have hi : Function.Injective f := by
    intro a b e
    exact Prod.ext (congrFun e 0) (congrFun e 1)
  have hs : Summable (fun k => term (π*σ) (sk squareTorus k)) := by
    simp_rw [term_eq]
    exact (summable_x_G squareTorus hσ).mul_left _
  refine le_trans (le_of_eq ?_) (hs.sum_le_tsum (u.image f)
    fun k _ => term_nonneg _ (sk_nonneg _ _))
  rw [Finset.sum_image hi.injOn]
  norm_num [u, f, sk_square, term, Finset.sum_insert]
  ring

theorem normalized_moment (T : Torus) (σ : ℝ) :
    exp (π*σ) * theta T (fun x => x * G σ x) = ∑' k, term (π*σ) (sk T k) := by
  simp_rw [term_eq, tsum_mul_left, theta]

/-- The bound stated after (deriv) holds uniformly on the entire half-line. -/
theorem moment_margin {σ : ℝ} (hσ : 1 ≤ σ) :
    0.0085 < exp (π*σ) * (theta squareTorus (fun x => x * G σ x) -
      theta triTorus (fun x => x * G σ x)) := by
  have ht : π ≤ π*σ := le_mul_of_one_le_right pi_pos.le hσ
  have hv := head_bound ht
  have hu := tri_bound ht
  have hw := square_bound (zero_lt_one.trans_le hσ)
  rw [mul_sub, normalized_moment, normalized_moment]
  unfold head at hv
  conv at hu => rhs; unfold term
  linarith

end SquareBounds

end Vortex
