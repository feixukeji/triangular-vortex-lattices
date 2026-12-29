import Vortex.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Laguerre coefficients of an admissible field

Absolute convergence of the generating series is proved twice. First we sum
the binomial transform against a geometric progression. Then we sum over
the entire reciprocal lattice using a majorant of positive Gaussian width.
-/
noncomputable section
open SQ SQ.Torus Filter Set
open scoped Real Topology
namespace Vortex
set_option maxHeartbeats 450000

def laguerre (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j+1), (j.choose k : ℝ) * (-x)^k / k.factorial

private def summand (t x : ℝ) (k j : ℕ) : ℝ :=
  (j.choose k : ℝ) * (-x)^k / k.factorial * t^j

private theorem sum_laguerre_row (t x : ℝ) (j : ℕ) :
    HasSum (fun k => summand t x k j) (laguerre j x * t^j) := by
  rw [laguerre,Finset.sum_mul]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  simp only [Finset.mem_range] at hk
  simp [summand,Nat.choose_eq_zero_of_lt (show j < k by omega)]

private theorem sum_laguerre_column {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (x : ℝ) (k : ℕ) :
    HasSum (summand t x k)
      ((1-t)⁻¹ * ((-x*t/(1-t))^k / k.factorial)) := by
  have hf : 0 < (k.factorial : ℝ) := by positivity
  have hs := hasSum_descFactorial_mul_geometric_of_norm_lt_one k
    (show ‖t‖ < 1 by rwa [Real.norm_of_nonneg ht])
  have h := hs.mul_left ((-x)^k / (k.factorial : ℝ)^2)
  have he : (-x)^k / (k.factorial : ℝ)^2 *
      ((k.factorial : ℝ) * t ^ k / (1-t)^(k+1)) =
      (1-t)⁻¹ * ((-x*t/(1-t))^k / k.factorial) := by
    rw [pow_succ, div_pow, mul_pow]
    have hp := sub_pos.mpr ht'
    field_simp
    ring
  rw [he] at h
  refine h.congr_fun fun j => ?_
  simp only [summand, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

private lemma transpose_real {ι κ : Type*} {f : ι → κ → ℝ} {g : ι → ℝ} {r : ℝ}
    (hs : Summable (Function.uncurry f)) (h : ∀ i, HasSum (f i) (g i)) (hg : HasSum g r) :
    HasSum (fun k => ∑' i, f i k) r := by
  have h' : Summable (fun k => ∑' i, f i k) := hs.prod_symm.prod
  have he : (∑' k, ∑' i, f i k) = r := by
    rw [hs.tsum_comm]
    simp_rw [fun i => (h i).tsum_eq]
    exact hg.tsum_eq
  exact he ▸ h'.hasSum

private theorem sum_laguerre_rhs (x t : ℝ) :
    HasSum (fun k : ℕ => (1-t)⁻¹ * ((-x*t/(1-t))^k / k.factorial))
      ((1-t)⁻¹ * Real.exp (-x*t/(1-t))) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (-x*t/(1-t))).mul_left (1-t)⁻¹

/-- Classical generating function, with absolute convergence. -/
theorem hasSum_laguerre {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (x : ℝ) :
    HasSum (fun j => laguerre j x * t^j) ((1-t)⁻¹ * Real.exp (-x*t/(1-t))) := by
  have hn : 0 ≤ Function.uncurry (summand t (-|x|)) := by
    rintro ⟨k,j⟩
    simp only [Pi.zero_apply, Function.uncurry, summand, neg_neg]
    positivity
  have h₁ := sum_laguerre_column ht ht' (-|x|)
  have hs : Summable (Function.uncurry (summand t (-|x|))) := by
    refine (summable_prod_of_nonneg hn).mpr ⟨fun k => (h₁ k).summable, ?_⟩
    exact (sum_laguerre_rhs (-|x|) t).summable.congr fun k => (h₁ k).tsum_eq.symm
  have hb : Summable (Function.uncurry (summand t x)) := by
    apply Summable.of_norm_bounded hs
    rintro ⟨k,j⟩
    simp only [Function.uncurry, summand, Real.norm_eq_abs, abs_mul, abs_div,
      abs_pow, abs_neg, abs_of_nonneg ht, Nat.abs_cast, neg_neg, le_refl]
  exact (transpose_real hb (sum_laguerre_column ht ht' x) (sum_laguerre_rhs x t)).congr_fun
    fun j => (sum_laguerre_row t x j).tsum_eq.symm

lemma abs_laguerre_le (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : |laguerre j x| ≤ laguerre j (-x) := by
  unfold laguerre
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast, abs_of_nonneg hx, neg_neg]

variable {T : Torus}

def lagWeight (j : ℕ) (x : ℝ) : ℝ := G 1 x * laguerre j (2 * π * x)

/-- Formula (lag), indexed by the full reciprocal lattice. -/
def B (u : State T) (j : ℕ) : ℝ := spectrum u (lagWeight j)

private def lagSeries (u : State T) (t c : ℝ) (k : Label) (j : ℕ) :=
  G 1 (sk T k) * laguerre j (c * (2 * π * sk T k)) * q u k * t^j

private lemma hasSum_lagSeries (u : State T) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (c : ℝ) (k : Label) : HasSum (lagSeries u t c k)
      ((1-t)⁻¹ * (G (1 + c * (2*t/(1-t))) (sk T k) * q u k)) := by
  let x := sk T k
  have h := (hasSum_laguerre ht ht' (c * (2 * π * x))).mul_left (G 1 x * q u k)
  have he : G 1 x * Real.exp (-(c * (2 * π * x))*t/(1-t)) =
      G (1 + c * (2*t/(1-t))) x := by
    rw [G, G, ← Real.exp_add]
    congr 1
    ring
  change HasSum _ ((1-t)⁻¹ * (G _ x * _))
  rw [← he]
  convert h using 1
  · funext j
    change G 1 x * _ * _ * _ = _
    dsimp only [lagSeries,x]
    ring
  · ring

private theorem summable_lagSeries (u : State T) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/3) :
    Summable (Function.uncurry (lagSeries u t 1)) := by
  have h₁ : t < 1 := by linarith
  have h₂ : 0 < 1 + (-1) * (2*t/(1-t)) := by
    rw [neg_one_mul, ← sub_eq_add_neg, sub_pos, div_lt_iff₀ (by linarith)]
    linarith
  have hn : 0 ≤ Function.uncurry (lagSeries u t (-1)) := by
    rintro ⟨k,j⟩
    have hl := (abs_nonneg _).trans (abs_laguerre_le j
      (mul_nonneg (by positivity) (sk_nonneg T k) : 0 ≤ 2 * π * sk T k))
    simp only [Pi.zero_apply, Function.uncurry, lagSeries, neg_one_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (G_pos _ _).le hl) (q_bounds u k).1)
      (pow_nonneg ht j)
  have hs : Summable (Function.uncurry (lagSeries u t (-1))) := by
    have he := hasSum_lagSeries u ht h₁ (-1)
    refine (summable_prod_of_nonneg hn).mpr ⟨fun k => (he k).summable, ?_⟩
    exact ((summable_Gq u h₂).mul_left (1-t)⁻¹).congr fun k => (he k).tsum_eq.symm
  apply Summable.of_norm_bounded hs
  rintro ⟨k,j⟩
  simp only [Function.uncurry, lagSeries, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg ht, abs_of_pos (G_pos _ _), abs_of_nonneg (q_bounds u k).1, one_mul, neg_one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_laguerre_le _ (mul_nonneg (by positivity) (sk_nonneg T k)))
      (G_pos _ _).le) (q_bounds u k).1) (pow_nonneg ht _)

theorem summable_lagWeight (u : State T) (j : ℕ) :
    Summable (fun k : Label => lagWeight j (sk T k) * q u k) := by
  have h := (summable_lagSeries u (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)).prod_symm.prod_factor j
  have he : (1/4 : ℝ)^j ≠ 0 := by positivity
  refine (h.mul_right (((1/4 : ℝ)^j)⁻¹)).congr fun k => ?_
  simp only [Function.uncurry, Prod.swap_prod_mk, lagSeries, lagWeight, one_mul,
    mul_inv_cancel_right₀ he]

/-- The Laguerre generating function evaluates exactly to the Gaussian spectrum. -/
theorem hasSum_B (u : State T) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/3) :
    HasSum (fun j => B u j * t^j) ((1-t)⁻¹ * spectrum u (G ((1+t)/(1-t)))) := by
  have ht₁ : t < 1 := by linarith
  have he : (1+t)/(1-t) = 1 + 1 * (2*t/(1-t)) := by
    have hp := sub_pos.mpr ht₁
    field_simp
    ring
  rw [he]
  have hσ : 0 < 1 + 1 * (2*t/(1-t)) := by rw [← he]; exact div_pos (by positivity) (by linarith)
  have h := transpose_real (summable_lagSeries u ht ht') (hasSum_lagSeries u ht ht₁ 1)
    ((summable_Gq u hσ).hasSum.mul_left (1-t)⁻¹)
  refine h.congr_fun fun j => ?_
  simp only [B, spectrum, lagWeight, lagSeries, one_mul, tsum_mul_right]

end Vortex
