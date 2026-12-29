module

public import ExactIntegration.Units

/-!
# Thin-layer pseudopotential units

The two relevant channels use the ordinary Laguerre polynomials 1 and
1−2x+x²/2. Gamma integrals evaluate each monomial, including the square
root in the dipolar term.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Vortex

private def pseudoTerm (b : ℝ) (j : ℕ) (x : ℝ) :=
  exp (-x) * x^j * (1 - b * √(x / (2*π)))

private theorem gamma_monomial (j : ℕ) :
    IntegrableOn (fun x : ℝ => exp (-x) * x^j) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), exp (-x) * x^j) = j.factorial := by
  have hp : 0 < (j:ℝ)+1 := by positivity
  simpa only [add_sub_cancel_right,Real.rpow_natCast,← Real.Gamma_eq_integral hp,
    Real.Gamma_nat_eq_factorial] using And.intro (Real.GammaIntegral_convergent hp)
      ((Real.Gamma_eq_integral hp).symm.trans (Real.Gamma_nat_eq_factorial j))

private theorem gamma_half_monomial (j : ℕ) :
    IntegrableOn (fun x : ℝ => exp (-x) * x^j * √x) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), exp (-x) * x^j * √x) =
      ((2*j+1).doubleFactorial:ℝ) * √π / 2^(j+1) := by
  have hp : 0 < (j:ℝ)+1+1/2 := by positivity
  have he : (fun x : ℝ => exp (-x) * x ^ ((j:ℝ)+1+1/2-1)) =ᵐ[volume.restrict (Ioi 0)]
      fun x => exp (-x) * x^j * √x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [show (j:ℝ)+1+1/2-1 = (j:ℝ)+1/2 by ring,Real.rpow_add hx,Real.rpow_natCast,
      ← Real.sqrt_eq_rpow,mul_assoc]
  exact ⟨(Real.GammaIntegral_convergent hp).congr he,
    (integral_congr_ae he.symm).trans ((Real.Gamma_eq_integral hp).symm.trans
      (Real.Gamma_nat_add_one_add_half j))⟩

private theorem pseudoTerm_eval (b : ℝ) (j : ℕ) :
    IntegrableOn (pseudoTerm b j) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), pseudoTerm b j x) =
      (j.factorial:ℝ) - b * (2*j+1).doubleFactorial / (2^(j+1) * √2) := by
  obtain ⟨hi,he⟩ := gamma_monomial j
  obtain ⟨hi',he'⟩ := gamma_half_monomial j
  have h : pseudoTerm b j =ᵐ[volume.restrict (Ioi 0)]
      fun x => exp (-x) * x^j - (b/√(2*π)) * (exp (-x) * x^j * √x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [pseudoTerm,Real.sqrt_div (mem_Ioi.mp hx).le]
    ring
  refine ⟨(hi.sub' (hi'.const_mul _)).congr h.symm, ?_⟩
  rw [integral_congr_ae h,integral_sub hi (hi'.const_mul _),integral_const_mul,he,he',
    Real.sqrt_mul (by norm_num)]
  field_simp

def V₀ (b : ℝ) := ∫ x in Ioi (0:ℝ), exp (-x) * (1 - b * √(x/(2*π)))

def V₂ (b : ℝ) := ∫ x in Ioi (0:ℝ),
  exp (-x) * (1 - 2*x + x^2/2) * (1 - b * √(x/(2*π)))

theorem V₀_eq (b : ℝ) : V₀ b = 1 - b / (2*√2) := by
  simpa [V₀,pseudoTerm,Nat.doubleFactorial] using (pseudoTerm_eval b 0).2

theorem V₂_eq (b : ℝ) : V₂ b = b / (16*√2) := by
  have hi (j : ℕ) := (pseudoTerm_eval b j).1
  have he : V₂ b = ∫ x in Ioi (0:ℝ),
      pseudoTerm b 0 x - 2 * pseudoTerm b 1 x + 1/2 * pseudoTerm b 2 x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    unfold pseudoTerm
    ring
  rw [he,integral_add ((hi 0).sub' ((hi 1).const_mul _)) ((hi 2).const_mul _),
    integral_sub (hi 0) ((hi 1).const_mul _),integral_const_mul,integral_const_mul,
    (pseudoTerm_eval b 0).2,(pseudoTerm_eval b 1).2,(pseudoTerm_eval b 2).2]
  norm_num [Nat.doubleFactorial,Nat.factorial]
  field_simp
  ring

theorem pseudopotential_ratio (b : ℝ) : V₂ b / V₀ b = b / (8*(2*√2-b)) := by
  rw [V₂_eq,V₀_eq,show 1 - b / (2*√2) = (2*√2-b)/(2*√2) by field_simp,
    show b / (16*√2) = (b/8)/(2*√2) by ring,div_div_div_cancel_right₀ (by positivity),div_div]

end Vortex
end
