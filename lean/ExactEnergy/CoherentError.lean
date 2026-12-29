import ExactEnergy.Coherent
import ExactFourier.Triangle

/-!
# Uniform control of the coherent trial states

Multiplication by the Toeplitz Gaussian gives a uniform estimate on the
density coefficients. Keeping the remaining half-Gaussian when taking
differences of squares makes the error summable even at zero thickness.
-/

open SQ SQ.Torus MeasureTheory Set
open scoped Real ComplexConjugate InnerProductSpace

noncomputable section
namespace Vortex

variable {T : Torus} {p : T.Phase}

def coherentTail (T : Torus) : ℝ :=
  ∑' m : Label, if m = 0 then 0 else G (1/4) (‖T.lat m‖ ^ 2)

lemma coherentTail_nonneg (T : Torus) : 0 ≤ coherentTail T := by
  refine tsum_nonneg fun m => ?_
  split
  · exact le_rfl
  · exact (G_pos _ _).le

lemma summable_coherentTail (T : Torus) :
    Summable (fun m : Label => if m = 0 then 0 else G (1/4) (‖T.lat m‖ ^ 2)) := by
  have h := (summable_G T (by norm_num : (0 : ℝ) < 1/4)).comp_injective
    (centralShift_injective T 0)
  apply Summable.of_nonneg_of_le _ _ h
  · intro m
    split
    · exact le_rfl
    · exact (G_pos _ _).le
  · intro m
    simp only [Function.comp_apply, centralShift, sub_zero, sk, T.ak_smul_N]
    split
    · exact (G_pos _ _).le
    · exact le_rfl

lemma G_half_sq (x : ℝ) : G (1/2) x * G (1/2) x = G 1 x := by
  rw [G, ← Real.exp_add, G]
  congr 1
  ring

lemma G_one_sq (x : ℝ) : G 1 x * G 1 x = G 2 x := by
  rw [G, ← Real.exp_add, G]
  congr 1
  ring

lemma G_le_one {x σ : ℝ} (hx : 0 ≤ x) (hσ : 0 ≤ σ) : G σ x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma G_half_shift_le (a b : ℂ) :
    G (1/2) (‖b‖ ^ 2) * G (1/2) (‖a - b‖ ^ 2) ≤ G (1/4) (‖a‖ ^ 2) := by
  have hn : ‖a‖ ^ 2 ≤ 2 * (‖b‖ ^ 2 + ‖a - b‖ ^ 2) := by
    have h := parallelogram_law_with_norm ℝ (a - b) b
    rw [sub_add_cancel] at h
    nlinarith [sq_nonneg ‖a - b - b‖]
  unfold G
  rw [← Real.exp_add, Real.exp_le_exp]
  linear_combination π / 4 * hn

/-- The unnormalized amplitude approximates a Gaussian after multiplication
by the Toeplitz factor. The bound holds for every frequency. -/
theorem coherent_error (p : T.Phase) (k : Label) :
    ‖(G (1/2) (sk T k) : ℂ) * A (coherent p) k -
      (G 1 (sk T k) : ℂ) * (T.N : ℂ)‖ ≤
        coherentTail T * (T.N : ℝ) := by
  rw [← finrank_sp p]
  have h := ((coherent_periodization p k).mul_left (G (1/2) (sk T k) : ℂ)).sub
    (hasSum_ite_eq (0 : Label) ((G 1 (sk T k) : ℂ) * (Module.finrank ℂ (Sp p) : ℂ)))
  refine h.norm_le_of_bounded ((summable_coherentTail T).hasSum.mul_right _) fun m => ?_
  by_cases hm : m = 0
  · subst m
    simp only [ite_true, coherentPhase_zero, one_mul, lat_zero, zero_sub, norm_neg, zero_mul,
      ← mul_assoc, ← Complex.ofReal_mul, sk, G_half_sq, sub_self, norm_zero]
    exact le_rfl
  · simp only [ite_eq_right hm, sub_zero, norm_mul, norm_coherentPhase, mul_one, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (G_pos _ _).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (G_half_shift_le (T.lat m) (T.ak k)) (Nat.cast_nonneg _)

lemma coherent_norm_error (p : T.Phase) (k : Label) :
    |G (1/2) (sk T k) * ‖A (coherent p) k‖ - G 1 (sk T k) * T.N| ≤
      coherentTail T * T.N := by
  have h := (abs_norm_sub_norm_le _ _).trans (coherent_error p k)
  simpa only [norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (G_pos _ _).le] using h

lemma coherent_mass_error (p : T.Phase) :
    |ms (coherent p) - T.N| ≤ coherentTail T * T.N := by
  simpa only [sk_zero, G_zero, one_mul, A_zero, Complex.norm_real,
    Real.norm_of_nonneg (ms_nonneg _)] using coherent_norm_error p 0

lemma coherent_mass_lower (p : T.Phase) (h : coherentTail T < 1/2) :
    (T.N : ℝ) < 2 * ms (coherent p) := by
  have hn : 0 < (T.N : ℝ) := by exact_mod_cast T.N_pos
  have he := (abs_le.mp (coherent_mass_error p)).1
  linarith [mul_lt_mul_of_pos_right h hn]

lemma coherent_norm_pos (p : T.Phase) (h : coherentTail T < 1/2) : 0 < ‖coherent p‖ := by
  have hm := coherent_mass_lower p h
  rw [← norm_sq_eq_mass] at hm
  nlinarith [norm_nonneg (coherent p), Nat.cast_nonneg (α := ℝ) T.N]

/-- The evaluation vector, normalized to unit mass. -/
def coherentState (p : T.Phase) (h : coherentTail T < 1/2) : State T :=
  State.mk p ((‖coherent p‖ : ℂ)⁻¹ • coherent p) (by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (coherent_norm_pos p h).ne'])

lemma coherentState_norm_A (p : T.Phase) (h : coherentTail T < 1/2) (k : Label) :
    ms (coherent p) * ‖A (coherentState p h).u k‖ = ‖A (coherent p) k‖ := by
  change ms (coherent p) * ‖A ((‖coherent p‖ : ℂ)⁻¹ • coherent p) k‖ = _
  rw [← norm_sq_eq_mass, A_def, A_def, map_smul, inner_smul_left, inner_smul_right,
    norm_mul, norm_mul, Complex.norm_conj, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]
  have hn := coherent_norm_pos p h
  field_simp

theorem coherentState_error (p : T.Phase) (h : coherentTail T < 1/2) (k : Label) :
    |G (1/2) (sk T k) * ‖A (coherentState p h).u k‖ - G 1 (sk T k)| ≤
      4 * coherentTail T := by
  have hms := coherent_mass_lower p h
  have hp : 0 < ms (coherent p) := by linarith [Nat.cast_nonneg (α := ℝ) T.N]
  have hd := coherentTail_nonneg T
  have hz := G_le_one (sk_nonneg T k) zero_le_one
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, mul_sub, mul_left_comm (ms (coherent p)),
    coherentState_norm_A, abs_of_pos hp]
  have he := coherent_norm_error p k
  have hm := coherent_mass_error p
  have h' : |G 1 (sk T k) * (ms (coherent p) - T.N)| ≤ coherentTail T * T.N := by
    rw [abs_mul, abs_of_pos (G_pos _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hm
  rw [abs_le] at he h' ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hms.le hd]

/-- The second Gaussian factor controls the absolute error of the power. -/
theorem coherentState_power_error (p : T.Phase) (h : coherentTail T < 1/2) (k : Label) :
    |G 1 (sk T k) * q (coherentState p h) k - G 2 (sk T k)| ≤
      8 * coherentTail T * G (1/2) (sk T k) := by
  have he := coherentState_error p h k
  have hA := norm_A_le (coherentState p h).u k
  rw [(coherentState p h).mass_one] at hA
  let x := sk T k
  let r := G (1/2) x * ‖A (coherentState p h).u k‖
  have hg := G_pos (1/2) x
  have hr : r ≤ G (1/2) x := mul_le_of_le_one_right hg.le hA
  have hr' : 0 ≤ r := mul_nonneg hg.le (norm_nonneg _)
  have hs : r + G 1 x ≤ 2 * G (1/2) x := by
    linarith [G_anti (sk_nonneg T k) (show (1 : ℝ)/2 ≤ 1 by norm_num)]
  have hh : G 1 x * q (coherentState p h) k = r ^ 2 := by
    rw [q, ← G_half_sq, sq r]
    unfold r
    ring
  have hd := coherentTail_nonneg T
  rw [hh, ← G_one_sq, ← sq, sq_sub_sq, abs_mul, abs_of_nonneg
    (add_nonneg hr' (G_pos 1 x).le)]
  refine (mul_le_mul hs he (abs_nonneg _) (by positivity)).trans ?_
  unfold x
  exact le_of_eq (by ring)

def trialConstant (b : ℝ) : ℝ := 8 * (1 + |b| * (1 + (π * (1/4))⁻¹))

lemma trial_weight_bound {a x : ℝ} (ha : 0 ≤ a) (b : ℝ) (hx : 0 ≤ x) :
    |1 - b * F a (Real.sqrt x)| * G (1/2) x ≤ trialConstant b / 8 * G (1/4) x := by
  have hF : F a (Real.sqrt x) ≤ 1 + x := by
    refine (F_le ha (Real.sqrt_nonneg _)).trans ?_
    nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1)]
  have hw : |1 - b * F a (Real.sqrt x)| ≤ 1 + |b| * (1 + x) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg (F_nonneg (Real.sqrt_nonneg _))]
    gcongr
  have hg := G_anti hx (show (1 : ℝ)/4 ≤ 1/2 by norm_num)
  have hm := mul_G_bound (show (0 : ℝ) < 1/2 by norm_num) hx
  rw [show (1:ℝ)/2/2 = 1/4 by norm_num] at hm
  apply (mul_le_mul_of_nonneg_right hw (G_pos _ _).le).trans
  unfold trialConstant
  linear_combination (1 + |b|) * hg + |b| * hm

/-- The plane-Gaussian lattice expression approximated by the coherent state. -/
def trialEnergy (T : Torus) (a b : ℝ) : ℝ :=
  theta T (G 2) - b * theta T (fun x => F a (Real.sqrt x) * G 2 x)

/-- Uniform error estimate after summation over all frequencies. -/
theorem coherentState_energy_error (p : T.Phase) (h : coherentTail T < 1/2)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    |energy a b (coherentState p h) - trialEnergy T a b| ≤
      trialConstant b * (coherentTail T * theta T (G (1/4))) := by
  let u := coherentState p h
  have hw := summable_mul_q u (summable_w T ha b)
  have hs := (summable_G T (show (0:ℝ) < 2 by norm_num)).hasSum
  have hF := (summable_FG T ha (show (0:ℝ) < 2 by norm_num)).hasSum
  have hx := hw.hasSum.sub (hs.sub (hF.mul_left b))
  have hd := coherentTail_nonneg T
  have hg := (summable_G T (by norm_num : (0 : ℝ) < 1/4)).hasSum
  rw [energy_eq, trialEnergy, ← Real.norm_eq_abs]
  refine hx.norm_le_of_bounded ((hg.mul_left (coherentTail T)).mul_left (trialConstant b))
    (fun k => ?_)
  rw [Real.norm_eq_abs]
  have he : w a b (sk T k) * q u k -
        (G 2 (sk T k) - b * (F a (Real.sqrt (sk T k)) * G 2 (sk T k))) =
      (1 - b * F a (Real.sqrt (sk T k))) * (G 1 (sk T k) * q u k - G 2 (sk T k)) := by
    unfold w
    ring
  rw [he, abs_mul]
  refine (mul_le_mul_of_nonneg_left (coherentState_power_error p h k)
    (abs_nonneg _)).trans ?_
  have hb := trial_weight_bound ha b (sk_nonneg T k)
  linear_combination (8 * coherentTail T) * hb

end Vortex
end
