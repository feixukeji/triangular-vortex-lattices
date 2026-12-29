import ExactFourier.HirotaJets

/-!
# Normal forms for the fourth Hirota equation

Translation, multiplication by a linear exponential and rescaling preserve
the equation. After normalization at a zero, the seventh derivative is
the only free parameter. A sixth root matches any two nonzero values.
-/

open SQ
namespace Vortex.Hirota
noncomputable section

set_option maxHeartbeats 500000

variable {F G : ℂ → ℂ}

lemma transform (h : Hirota F) (hd : Differentiable ℂ F) (A b r c : ℂ) :
    Hirota (fun x => A * (Complex.exp (b*x) * F (c+r*x))) := by
  refine (hirota_iff (by fun_prop)).mpr fun z => ?_
  have he : planePair (fun x => A * (Complex.exp (b*x) * F (c+r*x))) z =
      fun y => (A^2 * Complex.exp (2*b*z)) * planePair F (c+r*z) (r*y) := by
    funext y
    simp only [planePair]
    rw [show c+r*(z+y) = c+r*z+r*y by ring, show c+r*(z-y) = c+r*z-r*y by ring,
      show 2*b*z = b*(z+y)+b*(z-y) by ring, Complex.exp_add]
    ring
  have hc : Differentiable ℂ (planePair F (c+r*z)) := by unfold planePair; fun_prop
  rw [he,iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hc.contDiff]
  simp only [mul_zero,(hirota_iff hd).mp h]

/-- Taylor data after exponential normalization at a simple zero. -/
structure Normalized (F : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ F
  equation : Hirota F
  zero : F 0 = 0
  first : iteratedDeriv 1 F 0 = 1
  second : iteratedDeriv 2 F 0 = 0

theorem normalize (h : Hirota F) (hd : Differentiable ℂ F)
    (c : ℂ) (hz : F c = 0) (hn : iteratedDeriv 1 F c ≠ 0) :
    ∃ A b : ℂ, A ≠ 0 ∧ Normalized (fun x => A * (Complex.exp (b*x) * F (c+x))) := by
  let A := (iteratedDeriv 1 F c)⁻¹
  let b := -iteratedDeriv 2 F c / (2 * iteratedDeriv 1 F c)
  have hc (n : ℕ) : ContDiff ℂ n (fun x => F (c+x)) :=
    (show Differentiable ℂ _ by fun_prop).contDiff
  have he (n : ℕ) : ContDiff ℂ n (fun x => Complex.exp (b*x)) := by fun_prop
  have hn' : deriv F c ≠ 0 := by simpa only [iteratedDeriv_one] using hn
  refine ⟨A,b,inv_ne_zero hn,by fun_prop,?_,by simp [hz],?_,?_⟩
  · simpa only [one_mul] using h.transform hd A b 1 c
  · rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_mul
      (he 1).contDiffAt (hc 1).contDiffAt]
    norm_num [Finset.sum_range_succ,iteratedDeriv_comp_const_add, Nat.choose,
      iteratedDeriv_zero,hz,A,inv_mul_cancel₀ hn']
  · rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_mul
      (he 2).contDiffAt (hc 2).contDiffAt]
    norm_num [Finset.sum_range_succ,iteratedDeriv_comp_const_add, Nat.choose,
      iteratedDeriv_zero,hz,b]
    field_simp [hn']
    right
    ring

theorem Normalized.eq_of_seventh (hf : Normalized F) (hg : Normalized G)
    (h : iteratedDeriv 7 F 0 = iteratedDeriv 7 G 0) : F = G :=
  hf.equation.unique hg.equation hf.entire hg.entire hf.zero hg.zero
    (hf.first.trans_ne one_ne_zero) (hf.first.trans hg.first.symm)
    (hf.second.trans hg.second.symm) h

theorem Normalized.eq_id (hf : Normalized F) (h : iteratedDeriv 7 F 0 = 0) : F = id := by
  have hi : Normalized id := by
    refine ⟨differentiable_id,?_,rfl,?_,?_⟩ <;> norm_num [Hirota,iteratedDeriv_id]
  exact hf.eq_of_seventh hi (by simpa [iteratedDeriv_id] using h)

theorem Normalized.scale (hf : Normalized F) {r : ℂ} (hr : r ≠ 0) :
    Normalized (fun x => r⁻¹ * F (r*x)) := by
  have hd := hf.entire
  refine ⟨by fun_prop,?_,by simp [hf.zero],?_,?_⟩
  · simpa using hf.equation.transform hd r⁻¹ 0 r 0
  · rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hd.contDiff]
    simp [hf.first,hr]
  · rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hd.contDiff]
    simp [hf.second]

theorem Normalized.compare (hf : Normalized F) (hg : Normalized G)
    (h₁ : iteratedDeriv 7 F 0 ≠ 0) (h₂ : iteratedDeriv 7 G 0 ≠ 0) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ x : ℂ, F x = r⁻¹ * G (r*x) := by
  obtain ⟨r,hr⟩ : ∃ r : ℂ, r^6 = iteratedDeriv 7 F 0 / iteratedDeriv 7 G 0 :=
    ⟨_,Complex.cpow_nat_inv_pow _ (by decide : 6 ≠ 0)⟩
  have hn : r ≠ 0 := by
    intro hx
    rw [hx,zero_pow (by decide)] at hr
    exact div_ne_zero h₁ h₂ hr.symm
  refine ⟨r,hn,congrFun (hf.eq_of_seventh (hg.scale hn) ?_)⟩
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hg.entire.contDiff]
  dsimp only
  rw [mul_zero, show r^7 = r*r^6 by ring,hr]
  field_simp

end
end Vortex.Hirota
