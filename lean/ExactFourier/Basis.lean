import SQ.A.LLL

/-! # The oriented triangular lattice of area one -/

open Complex
open scoped Real ComplexConjugate

namespace SQ

noncomputable section

/-- The determinant is a convenient constructor for an oriented basis of ℂ. -/
lemma independent_of_area {a b : ℂ} (h : crs a b ≠ 0) :
    LinearIndependent ℝ ![a, b] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at hg
  have h₀ := Torus.crs_comb (g 0) (g 1) 0 1 a b
  have h₁ := Torus.crs_comb (g 0) (g 1) 1 0 a b
  simp [hg, crs] at h₀ h₁ h
  fin_cases i
  · exact h₀.resolve_right h
  · exact h₁.resolve_right h

/-- The one-flux torus specified by its two positively oriented generators. -/
def unitTorus (a b : ℂ) (h : crs a b = 1) : Torus where
  ω := basisOfLinearIndependentOfCardEqFinrank (independent_of_area (h ▸ one_ne_zero))
    (Module.finrank_eq_card_basis Complex.basisOneI).symm
  N := 1
  N_pos := by decide
  area := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; simpa using h

lemma unitTorus_zero (a b : ℂ) (h : crs a b = 1) : (unitTorus a b h).ω 0 = a := by
  rw [unitTorus]
  simp [coe_basisOfLinearIndependentOfCardEqFinrank]

lemma unitTorus_one (a b : ℂ) (h : crs a b = 1) : (unitTorus a b h).ω 1 = b := by
  rw [unitTorus]
  simp [coe_basisOfLinearIndependentOfCardEqFinrank]

def triBeta : ℝ := Real.sqrt 3 / 2

def triLength : ℝ := (Real.sqrt triBeta)⁻¹

def triTau : ℂ := 1 / 2 + triBeta * I

lemma triBeta_pos : 0 < triBeta := by unfold triBeta; positivity

lemma triBeta_sq : triBeta ^ 2 = 3 / 4 := by
  unfold triBeta
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

lemma triLength_sq : triLength ^ 2 = 1 / triBeta := by
  rw [triLength, inv_pow, Real.sq_sqrt triBeta_pos.le, one_div]

lemma triArea : crs triLength (triLength * triTau) = 1 := by
  have h := triBeta_pos.ne'
  have he : crs triLength (triLength * triTau) = triLength ^ 2 * triBeta := by
    simp [crs, triTau, sq, mul_assoc]
  rw [he, triLength_sq, div_mul_cancel₀ _ h]

/-- Unit-area triangular period cell in the orientation of the paper. -/
def triTorus : Torus := unitTorus triLength (triLength * triTau) triArea

def triBasis : Module.Basis (Fin 2) ℝ ℂ := triTorus.ω

lemma triBasis_zero : triBasis 0 = triLength := unitTorus_zero _ _ _

lemma triBasis_one : triBasis 1 = triLength * triTau := unitTorus_one _ _ _

lemma triTorus_N : triTorus.N = 1 := rfl

lemma triBasis_area : carea triBasis = 1 := by
  change |crs (triTorus.ω 0) (triTorus.ω 1)| = 1
  rw [triTorus.area, triTorus_N, Nat.cast_one, abs_one]

/-- The squared shell radius is the Eisenstein norm divided by β. -/
lemma norm_tri_lat_sq (k : Fin 2 → ℤ) :
    ‖triTorus.lat k‖ ^ 2 = ((k 0 : ℝ) ^ 2 + k 0 * k 1 + (k 1 : ℝ) ^ 2) / triBeta := by
  have h : triTorus.lat k = (triLength : ℂ) *
      (((k 0 : ℝ) + k 1 / 2 : ℝ) + ((k 1 : ℝ) * triBeta : ℝ) * I) := by
    change (k 0 : ℂ) * triBasis 0 + (k 1 : ℂ) * triBasis 1 = _
    rw [triBasis_zero, triBasis_one, triTau]
    push_cast
    ring
  rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, triLength_sq,
    Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow]
  rw [triBeta_sq]
  ring

end
end SQ
