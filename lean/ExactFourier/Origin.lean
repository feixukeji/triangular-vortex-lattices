import ExactFourier.Attainment
import Vortex.Correlation

/-!
# A uniform random origin on the magnetic cell

Sampling the unit square and using the period basis realizes the normalized
cell measure, for any positive flux. The density of the magnetically
recentered field is stationary. We also record the mean and second moment.
-/

open SQ SQ.Torus MeasureTheory Set Filter TriangularVortexLattices.ExactEnergy
open scoped Real ComplexConjugate Topology

namespace Vortex
noncomputable section

set_option maxHeartbeats 500000

variable {T : Torus}

def originPoint (T : Torus) (p : ℝ × ℝ) : ℂ := p.1 * T.ω 0 + p.2 * T.ω 1

theorem continuous_originPoint (T : Torus) : Continuous (originPoint T) := by
  unfold originPoint
  fun_prop

theorem uniform_mu01 : IsProbabilityMeasure mu01 := by
  constructor
  rw [mu01,← univ_prod_univ,Measure.prod_prod]
  simp [Real.volume_Ioc]

lemma avg_origin (T : Torus) {f : ℂ → ℂ} (hf : Continuous f) :
    T.avg f = ∫ p, f (originPoint T p) ∂mu01 :=
  iter_eq_mu (F := fun s t => f (originPoint T (s,t))) (hf.comp (continuous_originPoint T))

theorem cellAvg_origin (T : Torus) {f : ℂ → ℝ} (hf : Continuous f) :
    cellAvg T.ω f = ∫ p, f (originPoint T p) ∂mu01 := by
  apply Complex.ofReal_injective
  rw [← avg_ofReal,avg_origin T (f := fun z => (f z : ℂ)) (Complex.continuous_ofReal.comp hf),← integral_complex_ofReal]

/-- Translation by the negative sampled point places that point at zero. -/
def originField (u : State T) (p : ℝ × ℝ) (z : ℂ) := magTrans (-(originPoint T p)) u.u.fn z

lemma originField_LLL (u : State T) (p : ℝ × ℝ) : IsLLL (originField u p) :=
  isLLL_magTrans _ u.u.isLLL

lemma continuous_originField (u : State T) :
    Continuous (Function.uncurry (originField u)) := by
  have he := continuous_fn u.u
  unfold Function.uncurry originField
  simp only [magTrans_apply,crs,originPoint]
  fun_prop

lemma originField_density (u : State T) (p : ℝ × ℝ) (z : ℂ) :
    ‖originField u p z‖ ^ 2 = density u (z + originPoint T p) := by
  rw [originField,norm_magTrans,sub_neg_eq_add,density]

lemma density_continuous (u : State T) : Continuous (density u) := (continuous_fn u.u).norm.pow 2

/-- Stationarity for every continuous periodic observable of the sampled point. -/
theorem uniform_origin_translate (T : Torus) {f : ℂ → ℝ}
    (hf : Continuous f) (hp : ∀ j z, f (z - T.lat j) = f z) (x : ℂ) :
    (∫ p, f (originPoint T p + x) ∂mu01) = cellAvg T.ω f := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← avg_ofReal,← avg_translate (T := T) (F := fun z => (f z : ℂ))
    (fun j z => congrArg Complex.ofReal (hp j z)) x,avg_origin T (by fun_prop)]

theorem origin_density_mean (u : State T) (x : ℂ) :
    (∫ p, ‖originField u p x‖ ^ 2 ∂mu01) = 1 := by
  simp_rw [originField_density, add_comm x]
  rw [uniform_origin_translate T (density_continuous u)
    (fun j z => Complex.ofReal_injective (density_periodic u j z))]
  exact u.admissible.2.2

theorem origin_density_correlation (u : State T) (x y : ℂ) :
    (∫ p, ‖originField u p x‖ ^ 2 * ‖originField u p (x+y)‖ ^ 2 ∂mu01) = correlation u.u y := by
  let f z := density u z * density u (z+y)
  have hp (j z) : f (z-T.lat j) = f z := by
    unfold f density
    rw [sub_add_eq_add_sub,norm_fn_periodic,norm_fn_periodic]
  have hc : Continuous f := (density_continuous u).mul ((density_continuous u).comp (by fun_prop))
  rw [correlation_cell, ← uniform_origin_translate T hc hp x]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    dsimp only [f]
    rw [originField_density, originField_density, add_comm x (originPoint T p),
      add_comm (x+y), ← add_assoc]

theorem origin_density_secondMoment (u : State T) (x : ℂ) :
    (∫ p, (‖originField u p x‖ ^ 2) ^ 2 ∂mu01) = spectrum u (G 1) := by
  simpa only [add_zero,correlation_cell,← contact_parseval,pow_two] using
    origin_density_correlation u x 0

end
end Vortex
