module

public import ExactIntegration.Physical

/-!
# Physical units for perpendicular dipoles

The full axial Gaussian integral gives the averaged multiplier. The
dimensionless substitution uses the flux area 2π ℓB², so its scale is
a = √π ℓz/ℓB. The formulas also cover zero planar momentum.
-/

@[expose] public section
noncomputable section

open Real Set MeasureTheory Filter Topology
namespace Vortex

def physicalA (ℓz ℓB : ℝ) := √π * ℓz / ℓB

def axialAverage (q aS d : ℝ) : ℝ :=
  ∫ y : ℝ, exp (-(y^2)) * (aS + d * (3 * y^2 / (q^2+y^2) - 1))

private def axialKernel (q y : ℝ) := exp (-(y^2)) * q^2 / (q^2+y^2)

private theorem half_kernel {q : ℝ} (hq : 0 ≤ q) :
    2 * (∫ y in Ioi (0:ℝ), axialKernel q y) = π * q * erfcx q := by
  have h := F_eq_integral_rational_sq (show (0:ℝ) ≤ 1 by norm_num) hq
  simp only [F,one_mul,one_pow,neg_one_mul] at h
  have he : (fun y => axialKernel q y) =
      (fun y => q^2 * (exp (-(y^2)) / (q^2+y^2))) := by
    ext y
    unfold axialKernel
    ring
  rw [he,integral_const_mul,mul_assoc π,h]
  field_simp

theorem integral_axial_kernel {q : ℝ} (hq : 0 ≤ q) :
    (∫ y : ℝ, exp (-(y^2)) * q^2 / (q^2+y^2)) = π * q * erfcx q := by
  have h := integral_comp_abs (f := axialKernel q)
  rw [half_kernel hq] at h
  simpa only [axialKernel,sq_abs] using h

theorem axialAverage_eq {q : ℝ} (hq : 0 ≤ q) (aS d : ℝ) :
    axialAverage q aS d = √π * (aS + 2*d) - 3*d*(π*q*erfcx q) := by
  let f := fun y : ℝ => exp (-(y^2)) * (aS + d * (3 * y^2 / (q^2+y^2) - 1))
  have hg : IntegrableOn (fun y : ℝ => exp (-(y^2))) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)).integrableOn
      (s := Ioi 0)
  have hi : IntegrableOn (axialKernel q) (Ioi 0) := by
    refine hg.mono' ?_ ?_
    · unfold axialKernel
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' := mem_Ioi.mp hy
    rw [axialKernel,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (exp_pos _).le
  have he : (∫ y in Ioi (0:ℝ), f y) = ∫ y in Ioi (0:ℝ),
      exp (-(y^2)) * (aS+2*d) - 3*d*axialKernel q y := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' := mem_Ioi.mp hy
    unfold f axialKernel
    field_simp
    ring
  have ht : axialAverage q aS d = 2 * ∫ y in Ioi (0:ℝ), f y := by
    simpa only [axialAverage,f,sq_abs] using integral_comp_abs (f := f)
  have hg₀ : (∫ y in Ioi (0:ℝ), exp (-(y^2))) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [ht,he,integral_sub (hg.mul_const _) (hi.const_mul _),
    integral_mul_const,integral_const_mul,hg₀,← half_kernel hq]
  ring

theorem physicalA_momentum {ℓz ℓB : ℝ} (hB : 0 < ℓB) (r : ℝ) :
    ℓz * (2*π*r/(√(2*π)*ℓB)) / √2 = physicalA ℓz ℓB * r := by
  rw [physicalA,Real.sqrt_mul (by norm_num)]
  field_simp
  rw [Real.sq_sqrt (by norm_num),Real.sq_sqrt pi_pos.le]
  ring

/-- The perpendicular three-dimensional interaction after Gaussian
averaging and division by its zero-momentum value. -/
theorem physical_multiplier {ℓz ℓB r aS d : ℝ} (hz : 0 ≤ ℓz) (hB : 0 < ℓB) (hr : 0 ≤ r)
    (hp : 0 < aS + 2*d) :
    axialAverage (ℓz * (2*π*r/(√(2*π)*ℓB)) / √2) aS d / (√π * (aS+2*d)) =
      1 - physicalB (physicalA ℓz ℓB) aS d * F (physicalA ℓz ℓB) r := by
  have ha : 0 ≤ physicalA ℓz ℓB := by unfold physicalA; positivity
  rw [physicalA_momentum hB,axialAverage_eq (mul_nonneg ha hr),physicalB,F]
  field_simp
  linear_combination d * 3 * physicalA ℓz ℓB * r * erfcx (physicalA ℓz ℓB * r) *
    Real.sq_sqrt pi_pos.le

theorem physicalB_tendsto_zero (aS d : ℝ) :
    Tendsto (fun a => physicalB a aS d) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun a => physicalB a aS d) := by unfold physicalB; fun_prop
  simpa [physicalB] using h.tendsto 0

end Vortex
end
