import ExactFourier.Attainment

/-!
# Sixfold symmetry of the centred triangular holomorphic factor

A sixth-turn preserves the triangular lattice. The rotated wave vanishes
on the same divisor and thus is a scalar multiple of the original wave.
The nonzero derivative at the origin identifies the scalar.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 600000

lemma triTau_sq : triTau ^ 2 = triTau - 1 := by
  apply Complex.ext
  · simp [triTau, sq]
    nlinarith [triBeta_sq]
  · simp [triTau, sq]
    ring

lemma triTau_cube : triTau ^ 3 = -1 := by
  rw [pow_succ, triTau_sq, sub_mul, ← sq, triTau_sq, one_mul]
  ring

lemma triTau_six : triTau ^ 6 = 1 := by
  rw [show 6 = 3 * 2 by decide, pow_mul, triTau_cube]
  norm_num

lemma triTau_norm : ‖triTau‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm]
  simp [triTau, Complex.normSq_apply]
  nlinarith [triBeta_sq]

lemma triTau_four : triTau ^ 4 = -triTau := by
  rw [pow_succ, triTau_cube, neg_one_mul]

lemma triTau_four_ne_one : triTau ^ 4 ≠ 1 := by
  intro he
  rw [triTau_four] at he
  have h := congrArg Complex.re he
  norm_num [triTau] at h

lemma triTau_four_ne_tau : triTau ^ 4 ≠ triTau := by
  intro he
  rw [triTau_four] at he
  have h := congrArg Complex.re he
  norm_num [triTau] at h

lemma triTau_four_ne_sq : triTau ^ 4 ≠ triTau ^ 2 := by
  intro he
  rw [triTau_four, triTau_sq] at he
  have h := congrArg Complex.im he
  simp [triTau] at h
  linarith [triBeta_pos]

lemma triTau_lat (r : ℂ) (hr : ‖r‖ = 1) (k : Label) :
    triTau * (triRot r hr).lat k = (triRot r hr).lat ![-k 1, k 0 + k 1] := by
  rw [triRot_lat, triRot_lat]
  change triTau * (r * ((k 0 : ℂ) * triBasis 0 + (k 1 : ℂ) * triBasis 1)) =
    r * (((-k 1 : ℤ) : ℂ) * triBasis 0 + (((k 0 + k 1) : ℤ) : ℂ) * triBasis 1)
  rw [triBasis_zero, triBasis_one]
  push_cast
  linear_combination r * (k 1 : ℂ) * triLength * triTau_sq

theorem hf_rotate (r : ℂ) (hr : ‖r‖ = 1) (u : ℂ → ℂ) :
    hf (fun z => u (r * z)) = fun z => hf u (r * z) := by
  funext z
  simp only [hf, norm_mul, hr, one_mul]

lemma magTrans_rotate (r : ℂ) (hr : ‖r‖ = 1) (u : ℂ → ℂ) (a z : ℂ) :
    magTrans a (fun x => u (r * x)) z = magTrans (r * a) u (r * z) := by
  rw [magTrans_apply, magTrans_apply, crs_rotate r hr, mul_sub]

theorem centred_triangular_rotate {r : ℂ} {hr : ‖r‖ = 1} {u : ℂ → ℂ}
    (hz : (triRot r hr).SimpleZeros 0 u) (hu : IsLLL u)
    (hq : QuasiPeriodic (triRot r hr).ω u) (z : ℂ) :
    hf u (triTau * z) = triTau * hf u z := by
  let v (x : ℂ) := u (triTau * x)
  have hd : Differentiable ℂ (hf u) := hu
  have hv : IsLLL v := by
    change Differentiable ℂ (hf v)
    rw [show hf v = _ from hf_rotate triTau triTau_norm u]
    fun_prop
  have hvq : QuasiPeriodic (triRot r hr).ω v := by
    intro k
    obtain ⟨c,hc,he⟩ := hq ![-k 1,k 0 + k 1]
    refine ⟨c,hc,fun w => ?_⟩
    change magTrans ((triRot r hr).lat k) v w = _
    rw [show magTrans ((triRot r hr).lat k) v w = _ from magTrans_rotate triTau triTau_norm u _ _,
      triTau_lat]
    exact he (triTau * w)
  have hvz : ∀ w, u w = 0 → v w = 0 := by
    intro w hw
    obtain ⟨k,hk⟩ := (hz.1 w).mp hw
    refine (hz.1 _).mpr ⟨![-k 1,k 0 + k 1],?_⟩
    rw [hk, zero_add, zero_add, triTau_lat]
  obtain ⟨d,he⟩ := hz.proportional hv hu hvq hq hvz
  have hg : (fun w => hf u (triTau * w)) = (fun w => d * hf u w) := by
    rw [← hf_rotate triTau triTau_norm u]
    change hf v = _
    rw [he, hf_smul]
  have heq := ((hd (triTau * 0)).hasDerivAt.comp 0 ((hasDerivAt_id' (0 : ℂ)).const_mul triTau))
  change HasDerivAt (fun w => hf u (triTau * w)) _ _ at heq
  rw [hg, mul_zero, mul_one] at heq
  have hn := hz.2 0
  rw [lat_zero, add_zero] at hn
  have hd' : triTau = d := mul_right_cancel₀ hn (by
    rw [mul_comm triTau]
    exact heq.unique ((hd 0).hasDerivAt.const_mul d))
  rw [← hd'] at hg
  exact congrFun hg z

end
end Vortex
