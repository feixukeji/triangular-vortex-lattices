import ExactFourier.Origin

/-! # Characters of the random cell and finite Parseval identity -/

open SQ SQ.Torus MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology Classical

namespace Vortex
noncomputable section

set_option maxHeartbeats 550000

variable {T : Torus}

def cellWave (T : Torus) (k : Label) (z : ℂ) := mode (T.ak k) (-z)

theorem cellWave_continuous (T : Torus) (k : Label) : Continuous (cellWave T k) := by
  unfold cellWave mode crs
  fun_prop

lemma norm_mode (a x : ℂ) : ‖mode a x‖ = 1 := norm_cexp_two_pi _

lemma cellWave_norm (T : Torus) (k : Label) (z : ℂ) : ‖cellWave T k z‖ = 1 := norm_mode _ _

lemma cellWave_sub (T : Torus) (k : Label) (z w : ℂ) :
    cellWave T k (z-w) = cellWave T k z * mode (T.ak k) w := by
  rw [cellWave,cellWave,show -(z-w) = -z+w by abel, mode_add]

theorem density_series (u : State T) (z : ℂ) :
    HasSum (fun k => rhoHat u k * cellWave T k z) (density u z : ℂ) := by
  obtain ⟨s,t,rfl⟩ := T.coords z
  apply knEquiv.hasSum_iff.mp
  refine (Gd_fourier u.u s t).congr_fun fun n => ?_
  have he : coef2 (Gd u.u) n = rhoHat u (knEquiv n) := by rw [coef2_Gd,density_fourier]; rfl
  simp only [Function.comp_apply, he]
  apply congrArg (rhoHat u (knEquiv n) * ·)
  rw [show knEquiv n = kn n from rfl]
  rw [cellWave, mode, show crs (T.ak (kn n)) (-((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1)) =
      -crs (T.ak (kn n)) ((s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1) by simp [crs]; ring,
    crs_ak_point]
  congr 1
  simp only [kn,Matrix.cons_val_zero,Matrix.cons_val_one]
  push_cast
  ring

theorem summable_rhoHat (u : State T) : Summable (fun k => ‖rhoHat u k‖) := by
  have he := (density_series u 0).summable.norm
  simpa only [norm_mul,cellWave_norm,mul_one] using he

private lemma half_phase (T : Torus) {k : Label} (hk : k ≠ 0) :
    ∃ x : ℂ, mode (T.ak k) x = -1 := by
  have hex : ∃ s t : ℝ, (k 0 : ℝ) * t - (k 1 : ℝ) * s = 1/2 := by
    by_cases h : k 0 = 0
    · have h' : k 1 ≠ 0 := by
        intro h₁
        apply hk
        funext i
        fin_cases i <;> assumption
      have hn : (k 1 : ℝ) ≠ 0 := by exact_mod_cast h'
      exact ⟨-(1/2)/(k 1 : ℝ),0,by field_simp; ring⟩
    · have hn : (k 0 : ℝ) ≠ 0 := by exact_mod_cast h
      exact ⟨0,(1/2)/(k 0 : ℝ),by field_simp; ring⟩
  obtain ⟨s,t,h⟩ := hex
  use (s : ℂ) * T.ω 0 + (t : ℂ) * T.ω 1
  rw [mode,crs_ak_point,h,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

private lemma mode_average (T : Torus) {k : Label} (hk : k ≠ 0) :
    T.avg (mode (T.ak k)) = 0 := by
  obtain ⟨x,hx⟩ := half_phase T hk
  have hp (j z) : mode (T.ak k) (z-T.lat j) = mode (T.ak k) z := by
    rw [mode_sub,mode_lat,div_one]
  have he := avg_translate (T := T) (F := mode (T.ak k)) hp x
  have he' (z) : mode (T.ak k) (z + x) = -1 * mode (T.ak k) z := by
    rw [add_comm,mode_add,hx]
  simp_rw [he'] at he
  rw [avg_const_mul] at he
  linear_combination -he / 2

lemma cellWave_orthogonal (T : Torus) (j k : Label) :
    (∫ p, cellWave T j (originPoint T p) * conj (cellWave T k (originPoint T p)) ∂mu01) =
      if j = k then 1 else 0 := by
  have he (z : ℂ) : cellWave T j z * conj (cellWave T k z) = mode (T.ak (k-j)) z := by
    have hak : T.ak (k-j) = T.ak k - T.ak j := by
      rw [sub_eq_add_neg,ak_add,show T.ak (-j) = -T.ak j by simp [ak,lat_neg,neg_div],← sub_eq_add_neg]
    have hc : crs (T.ak k - T.ak j) z = crs (T.ak k) z - crs (T.ak j) z := by simp [crs,sub_mul]
    rw [cellWave,cellWave,mode,mode,mode,hak,hc,← Complex.exp_conj,← Complex.exp_add]
    congr 1
    simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,crs,map_neg,mul_neg,Complex.neg_im,Complex.ofReal_sub,Complex.ofReal_neg]
    ring
  simp_rw [he]
  split
  · rename_i h
    have := uniform_mu01
    simp [h,T.ak_zero,mode,crs]
  · rename_i h
    rw [← avg_origin T (f := mode (T.ak (k-j))) (by unfold mode crs; fun_prop)]
    exact mode_average T (sub_ne_zero.mpr (Ne.symm h))

theorem finite_cell_parseval (T : Torus) (s : Finset Label) (c : Label → ℂ) :
    (∫ p, ‖∑ k ∈ s, c k * cellWave T k (originPoint T p)‖ ^ 2 ∂mu01) = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  let g (j k : Label) (p : ℝ × ℝ) := c j * conj (c k) *
    (cellWave T j (originPoint T p) * conj (cellWave T k (originPoint T p)))
  have hc (j k) : Continuous (g j k) := by
    unfold g
    exact continuous_const.mul (((cellWave_continuous _ _).comp (continuous_originPoint _)).mul
      (continuous_star.comp ((cellWave_continuous _ _).comp (continuous_originPoint _))))
  have he (p) : ((‖∑ k ∈ s, c k * cellWave T k (originPoint T p)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ s, ∑ k ∈ s, g j k p := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [map_mul]
      unfold g
      ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum s (fun j _ => integrable_finsetSum s (fun k _ => integrable_mu01 (hc j k)))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finsetSum s (fun k _ => integrable_mu01 (hc j k))]
  simp only [g,integral_const_mul,cellWave_orthogonal]
  rw [Finset.sum_eq_single_of_mem j hj]
  · simp [Complex.mul_conj']
  · intro k _ hk
    simp [Ne.symm hk]

end
end Vortex
