import ExactIntegration.CellDistance
import ExactEnergy.LargeCell

/-!
# Exponential accuracy of the coherent trial

The closest reciprocal point away from zero gives an explicit exponential
rate for any fixed one-flux shape. The complex density coefficients have
the same uniform rate. The absolute error in energy grows by at most one
factor of the flux, uniformly down to zero thickness.
-/

noncomputable section
open SQ SQ.Torus Filter
open scoped Real Topology ComplexConjugate InnerProductSpace

namespace Vortex
set_option maxHeartbeats 550000

variable {T S : Torus}

def trialRate (S : Torus) : ℝ := π/8 * reciprocalMinimum S ^ 2

theorem trialRate_pos (S : Torus) : 0 < trialRate S := by
  have h := reciprocalMinimum_pos S
  unfold trialRate
  positivity

theorem trialTail_exp (S : Torus) {n : ℕ} (hn : 0 < n) :
    trialTail S n ≤ theta S (G (1/8)) * Real.exp (-trialRate S * (n:ℝ)^2) := by
  let R := Real.exp (-trialRate S * (n:ℝ)^2)
  let a (k : Label) := if k = 0 then (0:ℝ) else G (1/4) ((n:ℝ)^2 * sk S k)
  have ha (k : Label) : 0 ≤ a k := by
    unfold a
    split
    · exact le_rfl
    · exact (G_pos _ _).le
  have hR : 0 < R := Real.exp_pos _
  have hb (k : Label) : a k ≤ G (1/8) (sk S k) * R := by
    unfold a
    split
    · exact (mul_pos (G_pos _ _) hR).le
    rename_i hk
    have hmin : reciprocalMinimum S ≤ ‖freq S k‖ := by
      have hm : freq S k ∈ freq S '' {i | i ≠ 0} := ⟨k,hk,rfl⟩
      simpa only [dist_zero_left,reciprocalMinimum] using Metric.infDist_le_dist_of_mem (x := (0:ℂ)) hm
    rw [freq_norm] at hmin
    have hs : reciprocalMinimum S ^ 2 ≤ sk S k :=
      pow_le_pow_left₀ (reciprocalMinimum_pos S).le hmin 2
    have hL : (1:ℝ) ≤ n := by exact_mod_cast hn
    have he := le_mul_of_one_le_left (sk_nonneg S k) (one_le_pow₀ hL (n := 2))
    have he' := mul_le_mul_of_nonneg_left hs (sq_nonneg (n:ℝ))
    unfold R G trialRate
    rw [← Real.exp_add,Real.exp_le_exp]
    linear_combination π/8 * he + π/8 * he'
  have hg := (summable_G S (by norm_num : (0:ℝ) < 1/8)).mul_right R
  have ht := (Summable.of_nonneg_of_le ha hb hg).tsum_le_tsum hb hg
  rw [tsum_mul_right] at ht
  exact ht

private theorem coherentState_amplitude (p : T.Phase) (h : coherentTail T < 1/2) (k : Label) :
    (ms (coherent p) : ℂ) * A (coherentState p h).u k = A (coherent p) k := by
  change (ms (coherent p) : ℂ) * A ((‖coherent p‖ : ℂ)⁻¹ • coherent p) k = _
  rw [← norm_sq_eq_mass,Complex.ofReal_pow,A_def,A_def,map_smul,inner_smul_left,
    inner_smul_right,map_inv₀,Complex.conj_ofReal]
  have hn := Complex.ofReal_ne_zero.mpr (coherent_norm_pos p h).ne'
  field_simp

/-- Uniform complex coefficient bound after normalizing the wave. -/
theorem coherentState_density_error (p : T.Phase) (h : coherentTail T < 1/2) (k : Label) :
    ‖rhoHat (coherentState p h) k - (G 1 (sk T k) : ℂ)‖ ≤ 4 * coherentTail T := by
  have hms := coherent_mass_lower p h
  have hp : 0 < ms (coherent p) := by linarith [Nat.cast_nonneg (α := ℝ) T.N]
  have hd := coherentTail_nonneg T
  have hm := coherent_mass_error p
  have he := coherent_error p k
  let x : ℂ := (G (1/2) (sk T k) : ℂ) * A (coherent p) k
  let y : ℂ := (G 1 (sk T k) : ℂ)
  have h' : ‖y * ((T.N : ℂ) - (ms (coherent p) : ℂ))‖ ≤ coherentTail T * T.N := by
    rw [norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,
      Complex.norm_real ((T.N:ℝ)-ms (coherent p)),Real.norm_eq_abs,abs_sub_comm]
    have hy : ‖y‖ ≤ 1 := by
      rw [show y = (G 1 (sk T k) : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (G_pos _ _).le]
      exact G_le_one (sk_nonneg T k) zero_le_one
    exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans hm
  have heq : (ms (coherent p) : ℂ) * (rhoHat (coherentState p h) k - y) =
      (x - y * (T.N : ℂ)) + y * ((T.N : ℂ) - (ms (coherent p) : ℂ)) := by
    rw [mul_sub,density_fourier,mul_left_comm (ms (coherent p) : ℂ),coherentState_amplitude,
      show Real.exp (-(π * sk T k) / 2) = G (1/2) (sk T k) by unfold G; congr 1; ring]
    unfold x
    ring
  have ht := (norm_add_le (x - y * (T.N : ℂ)) (y * ((T.N : ℂ) - (ms (coherent p) : ℂ)))).trans
    (add_le_add he h')
  rw [← heq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at ht
  apply le_of_mul_le_mul_left _ hp
  exact ht.trans (by nlinarith [mul_le_mul_of_nonneg_left hms.le hd])

/-- The error is uniform over the whole growing reciprocal grid. -/
theorem trialSequence_density_exp (hS : S.N = 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k : Label,
      ‖rhoHat (trialSequence hS n).2 k - (G 1 (sk S k/(n:ℝ)^2) : ℂ)‖ ≤
        (4 * theta S (G (1/8))) * Real.exp (-trialRate S * (n:ℝ)^2) := by
  filter_upwards [trialSequence_good S] with n hn
  intro k
  let T := largeCell hS n hn.1
  let p := (state_nonempty T).some.phase
  have h : coherentTail T < 1/2 := by rw [largeCell_coherentTail]; exact hn.2
  have he := coherentState_density_error p h k
  rw [largeCell_coherentTail,largeCell_sk] at he
  rw [trialSequence,dite_eq_left hn,mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (trialTail_exp S hn.1) (by norm_num))

/-- The absolute error in replacing the energy by its Gaussian lattice sum
is bounded by a constant times N exp(-c N) with N = n². -/
theorem trialSequence_energy_exp (hS : S.N = 1) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {a : ℝ}, 0 ≤ a →
      |energy a b (trialSequence hS n).2 -
        (scaledTheta S n (G 2) - b * scaledTheta S n (fun x => F a (Real.sqrt x) * G 2 x))| ≤
        (5 * trialConstant b * theta S (G (1/8))) * (n:ℝ)^2 *
          Real.exp (-trialRate S * (n:ℝ)^2) := by
  have hq := (scaledG_residual S hS (by norm_num : (0:ℝ)<1/4)).eventually
    (gt_mem_nhds zero_lt_one)
  filter_upwards [trialSequence_good S,hq] with n hn hq'
  intro a ha
  let T := largeCell hS n hn.1
  let p := (state_nonempty T).some.phase
  have h : coherentTail T < 1/2 := by rw [largeCell_coherentTail]; exact hn.2
  have he := coherentState_energy_error p h ha b
  rw [trialEnergy, largeCell_theta, largeCell_theta, largeCell_coherentTail, largeCell_theta] at he
  rw [trialSequence, dite_eq_left hn]
  refine he.trans ?_
  have hL : (1:ℝ) ≤ n := by exact_mod_cast hn.1
  have ht : 0 ≤ trialTail S n := by
    have hr := coherentTail_nonneg T
    rw [largeCell_coherentTail] at hr
    exact hr
  have hg : scaledTheta S n (G (1/4)) ≤ 5*(n:ℝ)^2 := by
    change scaledTheta S n (G (1/4)) - (n:ℝ)^2/(1/4) < 1 at hq'
    linarith [one_le_pow₀ hL (n := 2)]
  have hm := mul_le_mul hg (trialTail_exp S hn.1) ht (by positivity)
  rw [mul_comm _ (trialTail S n)] at hm
  refine (mul_le_mul_of_nonneg_left hm (by unfold trialConstant; positivity :
    0 ≤ trialConstant b)).trans_eq ?_
  ring

end Vortex
end
