import Vortex.Model

/-!
# Convergence and signs of the infinite lattice energies

The Gaussian estimates hold on every period cell, with no lower bound on
the shortest vector. This includes the zero thickness dipolar multiplier.
-/
noncomputable section
open SQ SQ.Torus
open scoped Real
namespace Vortex

variable {T : Torus}

lemma sk_nonneg (T : Torus) (k : Label) : 0 ≤ sk T k := sq_nonneg _

@[simp] lemma sk_zero (T : Torus) : sk T 0 = 0 := by simp [sk, ak_zero]

lemma G_pos (σ x : ℝ) : 0 < G σ x := Real.exp_pos _

@[simp] lemma G_zero (σ : ℝ) : G σ 0 = 1 := by simp [G]

lemma G_anti {x σ τ : ℝ} (hx : 0 ≤ x) (h : σ ≤ τ) : G τ x ≤ G σ x := by
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h Real.pi_pos.le) hx)

lemma G_decay {σ : ℝ} (h : 0 < σ) :
    ∃ C, ∀ x, 0 ≤ x → |G σ x| ≤ C / (1 + x) ^ 2 := by
  obtain ⟨C,hC⟩ := exp_le_quad (mul_pos Real.pi_pos h)
  refine ⟨C, fun x hx => ?_⟩
  rw [abs_of_pos (G_pos _ _), G, ← neg_mul]
  exact hC x hx

theorem summable_G (T : Torus) {σ : ℝ} (h : 0 < σ) :
    Summable (fun k : Label => G σ (sk T k)) :=
  summable_radial_ak (T := T) (G_decay h)

theorem summable_mul_q (u : State T) {f : Label → ℝ} (hf : Summable f) :
    Summable (fun k => f k * q u k) := by
  apply Summable.of_norm_bounded hf.norm
  intro k
  rw [norm_mul, Real.norm_of_nonneg (q_bounds u k).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (q_bounds u k).2

theorem summable_Gq (u : State T) {σ : ℝ} (h : 0 < σ) :
    Summable (fun k : Label => G σ (sk T k) * q u k) :=
  summable_mul_q u (summable_G T h)

lemma mul_G_bound {σ x : ℝ} (hσ : 0 < σ) (_hx : 0 ≤ x) :
    x * G σ x ≤ (π * (σ / 2))⁻¹ * G (σ / 2) x := by
  let c := π * (σ / 2)
  have hc : 0 < c := by unfold c; positivity
  have hx' : x ≤ c⁻¹ * Real.exp (c * x) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hx' (G_pos σ x).le).trans (le_of_eq ?_)
  rw [mul_assoc, G, ← Real.exp_add, G]
  unfold c
  congr 2
  ring

/-- All polynomial moments exist, with no restriction on the flux. -/
theorem summable_pow_G (T : Torus) {σ : ℝ} (hσ : 0 < σ) (j : ℕ) :
    Summable (fun k : Label => sk T k ^ j * G σ (sk T k)) := by
  induction j generalizing σ with
  | zero => simpa using summable_G T hσ
  | succ j ih =>
    apply Summable.of_nonneg_of_le _ _ ((ih (half_pos hσ)).mul_left (π * (σ / 2))⁻¹)
    · intro k
      exact mul_nonneg (pow_nonneg (sk_nonneg T k) _) (G_pos _ _).le
    · intro k
      rw [pow_succ, mul_assoc, mul_left_comm (π * (σ / 2))⁻¹]
      exact mul_le_mul_of_nonneg_left (mul_G_bound hσ (sk_nonneg T k))
        (pow_nonneg (sk_nonneg T k) _)

theorem summable_x_G (T : Torus) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : Label => sk T k * G σ (sk T k)) := by
  simpa using summable_pow_G T hσ 1

theorem summable_FG (T : Torus) {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    Summable (fun k : Label => F a (Real.sqrt (sk T k)) * G σ (sk T k)) := by
  apply Summable.of_nonneg_of_le _ _ ((summable_G T hσ).add (summable_x_G T hσ))
  · intro k
    exact mul_nonneg (F_nonneg (Real.sqrt_nonneg _)) (G_pos _ _).le
  · intro k
    have hs := sk_nonneg T k
    have he : Real.sqrt (sk T k) ≤ 1 + sk T k := by
      nlinarith [Real.sq_sqrt hs, sq_nonneg (Real.sqrt (sk T k) - 1)]
    have H := mul_le_mul_of_nonneg_right ((F_le ha (Real.sqrt_nonneg _)).trans he)
      (G_pos σ (sk T k)).le
    simpa [add_mul] using H

def dipole (a : ℝ) (u : State T) := spectrum u (fun x => F a (Real.sqrt x) * G 1 x)

theorem summable_dipole (u : State T) {a : ℝ} (ha : 0 ≤ a) :
    Summable (fun k : Label => F a (Real.sqrt (sk T k)) * G 1 (sk T k) * q u k) :=
  summable_mul_q u (summable_FG T ha one_pos)

theorem summable_w (T : Torus) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Summable (fun k : Label => w a b (sk T k)) := by
  refine ((summable_G T one_pos).sub ((summable_FG T ha one_pos).mul_left b)).congr ?_
  intro k
  simp [w, sub_mul, mul_assoc]

theorem summable_energy (u : State T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Summable (fun k : Label => (1 - b * F a ‖freq T k‖) * ‖rhoHat u k‖ ^ 2) := by
  refine (summable_mul_q u (summable_w T ha b)).congr ?_
  intro k
  rw [density_power, freq_norm, w, sk, Real.sqrt_sq (norm_nonneg _), mul_assoc]

theorem energy_affine (u : State T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    energy a b u = spectrum u (G 1) - b * dipole a u := by
  rw [energy_eq, dipole, spectrum, spectrum, spectrum, ← tsum_mul_left,
    ← (summable_Gq u one_pos).tsum_sub ((summable_dipole u ha).mul_left b)]
  apply tsum_congr
  intro k
  unfold w
  ring

theorem one_le_contact (u : State T) : 1 ≤ spectrum u (G 1) := by
  have h := (summable_Gq u one_pos).le_tsum 0
    (fun k _ => mul_nonneg (G_pos _ _).le (q_bounds u k).1)
  simpa [spectrum] using h

theorem dipole_pos (u : State T) {a : ℝ} (ha : 0 ≤ a) : 0 < dipole a u := by
  let k : Label := (T.N : ℤ) • (![1,0] : Label)
  have hk : k ≠ 0 := by
    intro e
    have h := congrFun e 0
    simp [k, T.N_pos.ne'] at h
  apply (summable_dipole u ha).tsum_pos (i := k)
  · intro j
    exact mul_nonneg (mul_nonneg (F_nonneg (Real.sqrt_nonneg _)) (G_pos _ _).le)
      (q_bounds u j).1
  · rw [show q u k = 1 from q_central u _, mul_one]
    exact mul_pos (F_pos (Real.sqrt_pos.mpr (sk_pos T hk))) (G_pos _ _)

theorem energy_strictAnti (u : State T) {a : ℝ} (ha : 0 ≤ a) :
    StrictAnti (fun b => energy a b u) := by
  intro b c h
  dsimp only
  rw [energy_affine u ha, energy_affine u ha]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right h (dipole_pos u ha)) _

theorem energy_nonpositive_coupling (u : State T) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) :
    1 ≤ spectrum u (G 1) ∧ spectrum u (G 1) ≤ energy a b u := by
  rw [energy_affine u ha]
  exact ⟨one_le_contact u, by linarith [mul_nonpos_of_nonpos_of_nonneg hb (dipole_pos u ha).le]⟩

end Vortex
