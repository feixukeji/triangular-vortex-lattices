module

public import ExactIntegration.Mills
public import ExactIntegration.Thickness

/-!
# Certified response intervals

Use differential comparison at small radii and the positive continued
fraction at larger ones. Monotonicity lets rational endpoints enclose
the response even when the physical radius contains a square root.
-/

@[expose] public section
noncomputable section
open Real Set
namespace Vortex.Mills

theorem sqrt_pi_tight :
    1.77245385090551602729 < √π ∧ √π < 1.77245385090551602731 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d20]
  · nlinarith [Real.sq_sqrt Real.pi_pos.le,Real.pi_lt_d20]

private theorem evenSum_nonneg (n : ℕ) (x : ℝ) : 0 ≤ evenSum n x := by
  have he : ∀ j, 0 ≤ evenCoeff j := by
    intro j
    induction j with
    | zero => norm_num [evenCoeff]
    | succ j ih => rw [evenCoeff]; positivity
  induction n with
  | zero => norm_num [evenSum]
  | succ n ih =>
    rw [evenSum]
    exact add_nonneg ih (mul_nonneg (he _) (Even.pow_nonneg (even_two_mul _) _))

def ResponseRange (l h L H : ℝ) := L ≤ response l ∧ response h ≤ H

theorem ResponseRange.mem {l h L H x : ℝ} (r : ResponseRange l h L H)
    (hl : 0 ≤ l) (hx : x ∈ Icc l h) : response x ∈ Icc L H :=
  ⟨r.1.trans (response_mono hl (hl.trans hx.1) hx.1),
    (response_mono (hl.trans hx.1) (hl.trans (hx.1.trans hx.2)) hx.2).trans r.2⟩

theorem ResponseRange.taylor {l h L H : ℝ} (n : ℕ)
    (hl : l ∈ Icc 0 3) (hh : h ∈ Icc 0 3)
    (hc : oddCoeff n * 3 ≤ √π * evenCoeff n)
    (hc' : √π * 3 * evenCoeff (n+1) ≤ oddCoeff n)
    (hL : L ≤ l * (1.77245385090551602729 * evenSum n l - oddSum n l))
    (hH : h * (1.77245385090551602731 * evenSum (n+1) h - oddSum n h) ≤ H) :
    ResponseRange l h L H := by
  constructor
  · exact hL.trans (mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (mul_le_mul_of_nonneg_right sqrt_pi_tight.1.le
        (evenSum_nonneg n l)) _).trans (Y_lower_at n hc hl)) hl.1)
  · exact (mul_le_mul_of_nonneg_left
      ((Y_upper_at n hc' hh).trans (sub_le_sub_right
        (mul_le_mul_of_nonneg_right sqrt_pi_tight.2.le (evenSum_nonneg _ h)) _)) hh.1).trans hH

theorem ResponseRange.fraction {l h L H : ℝ} (n : ℕ) (hl : 0 < l) (hh : 0 < h)
    (hL : L ≤ low (l^2) n) (hH : high (h^2) n ≤ H) : ResponseRange l h L H :=
  ⟨hL.trans (response_bounds hl n).1, (response_bounds hh n).2.trans hH⟩

end Vortex.Mills
end
