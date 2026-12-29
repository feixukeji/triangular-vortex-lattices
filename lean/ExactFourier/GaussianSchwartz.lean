import Mathlib

open MeasureTheory
open scoped Real FourierTransform SchwartzMap ContDiff

namespace Vortex

section Decay

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {u : E → F}

private def RapidDecay (u : E → F) : Prop :=
  ∀ k : ℕ, ∃ A : ℝ, ∀ x, (1 + ‖x‖) ^ k * ‖u x‖ ≤ A

private lemma RapidDecay.pow_bound (hu : RapidDecay u) (k : ℕ) :
    ∃ A : ℝ, ∀ x, ‖x‖ ^ k * ‖u x‖ ≤ A := by
  obtain ⟨A, hA⟩ := hu k
  refine ⟨A, fun x ↦ le_trans ?_ (hA x)⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) k) (norm_nonneg _)

private lemma rapidDecay_of_gaussian {c C : ℝ} (hc : 0 < c)
    (h : ∀ x, ‖u x‖ ≤ C * Real.exp (-c * ‖x‖ ^ 2)) : RapidDecay u := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  intro k
  refine ⟨C * Real.exp ((k : ℝ) ^ 2 / (4 * c)), fun x ↦ ?_⟩
  have he : 1 + ‖x‖ ≤ Real.exp ‖x‖ := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  calc
    _ ≤ Real.exp ‖x‖ ^ k * (C * Real.exp (-c * ‖x‖ ^ 2)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) he k) (h x) (norm_nonneg _) (by positivity)
    _ = C * Real.exp (k * ‖x‖ + -c * ‖x‖ ^ 2) := by
      rw [mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      rw [le_div_iff₀ (by positivity : 0 < 4 * c)]
      linarith only [sq_nonneg (2 * c * ‖x‖ - k)]

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- A first-order difference at distance `t` controls the derivative up to an error `B * t`. -/
private lemma norm_fderiv_le_of_local_bound (hu : Differentiable ℝ u)
    (hd : Differentiable ℝ (fderiv ℝ u)) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ B) {x : E} {M t : ℝ}
    (hM : 0 ≤ M) (ht : 0 < t) (h : ∀ y, ‖y - x‖ ≤ t → ‖u y‖ ≤ M * t ^ 2) :
    ‖fderiv ℝ u x‖ ≤ (M + M + B) * t := by
  have hB₀ := (norm_nonneg (fderiv ℝ (fderiv ℝ u) x)).trans (hB x)
  have hvar (z : E) (hz : z ∈ Metric.closedBall x t) :
      ‖fderiv ℝ u z - fderiv ℝ u x‖ ≤ B * t := by
    rw [Metric.mem_closedBall, dist_eq_norm_sub] at hz
    exact ((convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ hd p) (fun p _ ↦ hB p) (Set.mem_univ x) (Set.mem_univ z)).trans
        (mul_le_mul_of_nonneg_left hz hB₀)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv ↦ ?_
  let y := x + t • v
  have hy : ‖y - x‖ = t := by
    simp [y, norm_smul, Real.norm_of_nonneg ht.le, hv]
  have hr := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ hu z) hvar (Metric.mem_closedBall_self ht.le)
    (show y ∈ Metric.closedBall x t by rw [Metric.mem_closedBall, dist_eq_norm_sub, hy])
  rw [hy] at hr
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    t * ‖fderiv ℝ u x v‖ = ‖fderiv ℝ u x (y - x)‖ := by
      simp [y, norm_smul, Real.norm_of_nonneg ht.le]
    _ ≤ ‖u y - u x‖ + ‖u y - u x - fderiv ℝ u x (y - x)‖ :=
      norm_le_norm_add_norm_sub _ _
    _ ≤ (M * t ^ 2 + M * t ^ 2) + B * t * t :=
      add_le_add (norm_sub_le_of_le (h y hy.le) (h x (by simpa using ht.le))) hr
    _ = t * ((M + M + B) * t) := by ring

private lemma RapidDecay.fderiv (hr : RapidDecay u) (hu : Differentiable ℝ u)
    (hd : Differentiable ℝ (fderiv ℝ u)) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ B) : RapidDecay (fderiv ℝ u) := by
  intro k
  obtain ⟨A, hA⟩ := hr (k * 2)
  have hA₀ : 0 ≤ A := (norm_nonneg (u 0)).trans (by simpa using hA 0)
  let M := 2 ^ (k * 2) * A
  refine ⟨M + M + B, fun x ↦ ?_⟩
  let w := (1 + ‖x‖) ^ k
  have hw : 1 ≤ w := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hp : 0 < w := zero_lt_one.trans_le hw
  -- On the ball of radius `w⁻¹`, the weights at `x` and `y` differ by at most `2 ^ k`.
  apply (le_mul_inv_iff₀' hp).mp
  refine norm_fderiv_le_of_local_bound hu hd hB (by unfold M; positivity) (inv_pos.mpr hp) ?_
  intro y hy
  have hxy : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by
    linarith only [norm_le_norm_add_norm_sub y x, hy.trans (inv_le_one_of_one_le₀ hw),
      norm_nonneg y]
  rw [inv_pow, le_mul_inv_iff₀' (pow_pos hp 2)]
  calc
    w ^ 2 * ‖u y‖ = (1 + ‖x‖) ^ (k * 2) * ‖u y‖ := by rw [pow_mul]
    _ ≤ (2 * (1 + ‖y‖)) ^ (k * 2) * ‖u y‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxy _) (norm_nonneg _)
    _ ≤ M := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hA y) (by positivity)

private lemma rapidDecay_iteratedFDeriv (hu : ContDiff ℝ ∞ u) (hr : RapidDecay u)
    (hb : ∀ n : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ n u x‖ ≤ B) (n : ℕ) :
    RapidDecay (iteratedFDeriv ℝ n u) := by
  induction n generalizing F with
  | zero => simpa only [RapidDecay, norm_iteratedFDeriv_zero] using hr
  | succ n ih =>
    obtain ⟨hd, hs⟩ := contDiff_infty_iff_fderiv.mp hu
    have hb' : ∀ i : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ i (fderiv ℝ u) x‖ ≤ B := by
      intro i
      simpa only [norm_iteratedFDeriv_fderiv] using hb (i + 1)
    obtain ⟨B, hB⟩ := hb' 1
    simp only [norm_iteratedFDeriv_one] at hB
    have hr' := hr.fderiv hd (contDiff_infty_iff_fderiv.mp hs).1 hB
    simpa only [RapidDecay, norm_iteratedFDeriv_fderiv] using ih hs hr' hb'

end Decay

/-- Gaussian bounds on a continuous function and its Fourier transform imply Schwartz regularity. -/
theorem schwartz_of_gaussian_pair {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : Continuous f)
    {c C : ℝ} (hc : 0 < c) (h : ∀ x, ‖f x‖ ≤ C * Real.exp (-c * ‖x‖ ^ 2))
    (hg : ∀ x, ‖𝓕 f x‖ ≤ C * Real.exp (-c * ‖x‖ ^ 2)) :
    ∃ g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ), (g : EuclideanSpace ℝ (Fin 2) → ℂ) = f := by
  have hr := rapidDecay_of_gaussian hc h
  have hm (k : ℕ) : Integrable (fun x ↦ ‖x‖ ^ k * ‖f x‖) := by
    obtain ⟨A, hA⟩ := hr.pow_bound 0
    simp only [pow_zero, one_mul] at hA
    obtain ⟨B, hB⟩ :=
      hr.pow_bound (k + (volume : Measure (EuclideanSpace ℝ (Fin 2))).integrablePower)
    exact integrable_of_le_of_pow_mul_le hA hB hf.aestronglyMeasurable
  have hi : Integrable f := by
    apply (integrable_norm_iff hf.aestronglyMeasurable).mp
    simpa only [pow_zero, one_mul] using hm 0
  have hs : ContDiff ℝ ∞ (𝓕 f) := Real.contDiff_fourier (fun k _ ↦ hm k)
  have hb (n : ℕ) : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (𝓕 f) x‖ ≤ B := by
    rw [Real.iteratedFDeriv_fourier (N := ⊤) (fun k _ ↦ hm k) hi.1 (le_top (a := (n : ℕ∞)))]
    exact ⟨_, Real.norm_fourier_le_integral_norm _⟩
  have hd := rapidDecay_iteratedFDeriv hs (rapidDecay_of_gaussian hc hg) hb
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := ⟨𝓕 f, hs, fun k n ↦ (hd n).pow_bound k⟩
  exact ⟨𝓕⁻ g, (SchwartzMap.fourierInv_coe g).trans (hf.fourierInv_fourier_eq hi g.integrable)⟩

end Vortex
