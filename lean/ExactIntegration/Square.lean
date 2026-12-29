import Vortex.Gaussian
import ExactIntegration.SquareShells
import ExactEnergy.Mixture
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Square crossing for the one-flux energies

In §4.1 the denominator in (b2) is positive because the difference of
the Gaussian theta series decreases strictly to zero on [1,∞). This
file proves that comparison, the positive Gaussian-mixture formula,
and the resulting crossing for every nonnegative thickness.
-/

noncomputable section
open SQ SQ.Torus Real Set Filter MeasureTheory
open scoped Topology
open TriangularVortexLattices.ExactEnergy

namespace Vortex

/-- Difference of the two infinite lattice sums, square minus triangular.
As for `theta`, the argument of the multiplier is squared radius. -/
def Δ (P : ℝ → ℝ) := theta squareTorus P - theta triTorus P

def Δθ (σ : ℝ) := Δ (G σ)

theorem hasDerivAt_Δθ {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt Δθ (-π * Δ (fun x => x * G σ x)) σ := by
  unfold Δ
  rw [mul_sub]
  exact (hasDerivAt_theta squareTorus hσ).fun_sub (hasDerivAt_theta triTorus hσ)

/-- The quantitative derivative estimate in §4.1. -/
theorem Δθ_deriv_margin {σ : ℝ} (hσ : 1 ≤ σ) :
    0.0085 < -exp (π*σ) / π * deriv Δθ σ := by
  rw [(hasDerivAt_Δθ (zero_lt_one.trans_le hσ)).deriv, ← mul_assoc,
    show -exp (π*σ) / π * -π = exp (π*σ) by field_simp]
  exact SquareBounds.moment_margin hσ

theorem Δθ_strictAnti : StrictAntiOn Δθ (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro σ hσ
    exact (hasDerivAt_Δθ (zero_lt_one.trans_le hσ)).continuousAt.continuousWithinAt
  intro σ hσ
  have h : 1 ≤ σ := interior_subset hσ
  have hp : 0 < exp (π*σ) * Δ (fun x => x * G σ x) :=
    lt_trans (by norm_num : (0:ℝ) < 0.0085) (SquareBounds.moment_margin h)
  rw [(hasDerivAt_Δθ (zero_lt_one.trans_le h)).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) (pos_of_mul_pos_right hp (exp_pos _).le)

/-- Dominated convergence of the Gaussian lattice sum to the origin term. -/
theorem tendsto_theta_atTop (T : Torus) : Tendsto (fun σ => theta T (G σ)) atTop (𝓝 1) := by
  have h : ∀ k : Label, Tendsto (fun σ => G σ (sk T k)) atTop
      (𝓝 (if k = 0 then 1 else 0)) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    simp only [hk, ↓reduceIte]
    refine tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact (tendsto_mul_const_atTop_of_pos (sk_pos T hk)).mpr
      ((tendsto_const_mul_atTop_of_pos pi_pos).mpr tendsto_id)
  have hh : ∀ᶠ σ in atTop, ∀ k : Label, ‖G σ (sk T k)‖ ≤ G 1 (sk T k) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with σ hσ k
    rw [Real.norm_of_nonneg (G_pos _ _).le]
    exact G_anti (sk_nonneg _ _) hσ
  have hz : (∑' k : Label, if k = 0 then (1 : ℝ) else 0) = 1 :=
    (hasSum_ite_eq (0 : Label) (1 : ℝ)).tsum_eq
  simpa only [theta,hz] using
    (tendsto_tsum_of_dominated_convergence (f := fun σ k => G σ (sk T k))
      (g := fun k => if k = 0 then 1 else 0) (summable_G T one_pos) h hh)

theorem tendsto_Δθ : Tendsto Δθ atTop (𝓝 0) := by
  rw [← sub_self (1 : ℝ)]
  exact (tendsto_theta_atTop squareTorus).sub (tendsto_theta_atTop triTorus)

theorem Δθ_pos {σ : ℝ} (hσ : 1 ≤ σ) : 0 < Δθ σ := by
  have hv : σ < σ + 1 := by linarith
  refine lt_of_le_of_lt ?_ (Δθ_strictAnti hσ (hσ.trans hv.le) hv)
  apply le_of_tendsto tendsto_Δθ
  filter_upwards [eventually_gt_atTop (σ+1)] with τ hτ
  exact (Δθ_strictAnti (hσ.trans hv.le) (hσ.trans (hv.trans hτ).le) hτ).le

/-- The multiplier of the dipolar term on a one-flux lattice. -/
def FG (a x : ℝ) := F a (√x) * G 1 x

private def diffusion (u : ℝ) := 1 + u / π

private theorem diffusion_gt {u : ℝ} (hu : 0 < u) : 1 < diffusion u := by
  unfold diffusion
  exact lt_add_of_pos_right _ (div_pos hu pi_pos)

private def mixtureTerm (a x u : ℝ) :=
  (G 1 x - G (diffusion u) x) * nuDensity a u

private theorem mixtureTerm_eq (a x u : ℝ) (hx : 0 ≤ x) :
    mixtureTerm a x u = (1 - exp (-u * (√x)^2)) * nuDensity a u * G 1 x := by
  unfold mixtureTerm diffusion G
  rw [Real.sq_sqrt hx, show -(π * (1 + u / π) * x) = -u * x + -(π * 1 * x) by
    field_simp; ring, exp_add]
  ring

private theorem integrable_mixtureTerm {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    IntegrableOn (mixtureTerm a x) (Ioi 0) := by
  simp_rw [funext (fun u => mixtureTerm_eq a x u hx)]
  exact (integrableOn_diff ha (sqrt_nonneg _)).mul_const _

private theorem integral_mixtureTerm {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (∫ u in Ioi (0 : ℝ), mixtureTerm a x u) = FG a x := by
  simp_rw [fun u => mixtureTerm_eq a x u hx, integral_mul_const, FG,
    F_eq_integral_diff ha (sqrt_nonneg _)]

private theorem mixtureTerm_nonneg (a : ℝ) {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    0 ≤ mixtureTerm a x u :=
  mul_nonneg (sub_nonneg.mpr (G_anti hx (diffusion_gt hu).le)) (by unfold nuDensity; positivity)

private def mixtureSum (T : Torus) (a u : ℝ) :=
  (theta T (G 1) - theta T (G (diffusion u))) * nuDensity a u

private theorem integral_mixtureSum (T : Torus) {a : ℝ} (ha : 0 ≤ a) :
    (∫ u in Ioi (0 : ℝ), mixtureSum T a u) = theta T (FG a) := by
  have hi (k : Label) : IntegrableOn (mixtureTerm a (sk T k)) (Ioi 0) :=
    integrable_mixtureTerm ha (sk_nonneg T k)
  have hs : Summable (fun k => ∫ u in Ioi (0 : ℝ), ‖mixtureTerm a (sk T k) u‖) := by
    refine (summable_FG T ha one_pos).congr ?_
    intro k
    change FG a (sk T k) = _
    rw [← integral_mixtureTerm ha (sk_nonneg _ _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu =>
      (Real.norm_of_nonneg (mixtureTerm_nonneg a hu (sk_nonneg T k))).symm
  have h := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [fun k => integral_mixtureTerm ha (sk_nonneg T k)] at h
  rw [theta,h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hσ := zero_lt_one.trans (diffusion_gt hu)
  simp only [mixtureSum, theta, mixtureTerm, tsum_mul_right,
    (summable_G T one_pos).tsum_sub (summable_G T hσ)]

theorem theta_FG_pos (T : Torus) {a : ℝ} (ha : 0 ≤ a) : 0 < theta T (FG a) := by
  apply (summable_FG T ha one_pos).tsum_pos (i := ![1,0])
  · exact fun k => mul_nonneg (F_nonneg (sqrt_nonneg _)) (G_pos _ _).le
  · have hk : (![1,0] : Label) ≠ 0 := by
      intro h
      have h₀ := congrFun h 0
      simp at h₀
    exact mul_pos (F_pos (Real.sqrt_pos.mpr (sk_pos T hk))) (G_pos _ _)

private theorem integrable_mixtureSum (T : Torus) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (mixtureSum T a) (Ioi 0) := by
  by_contra hn
  have hp := theta_FG_pos T ha
  rw [← integral_mixtureSum T ha,integral_undef hn] at hp
  exact (lt_irrefl _) hp

/-- Gaussian-mixture identity for the actual difference of both absolutely
convergent dipolar sums. -/
theorem Δ_FG_integral {a : ℝ} (ha : 0 ≤ a) :
    Δ (FG a) = ∫ u in Ioi (0 : ℝ), (Δθ 1 - Δθ (1 + u / π)) * nuDensity a u := by
  rw [Δ,← integral_mixtureSum squareTorus ha,← integral_mixtureSum triTorus ha,
    ← integral_sub (integrable_mixtureSum _ ha) (integrable_mixtureSum _ ha)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  unfold mixtureSum Δθ Δ diffusion
  ring

/-- Strict sign of the denominator of (b2), including zero thickness. -/
theorem Δ_FG_pos {a : ℝ} (ha : 0 ≤ a) : 0 < Δ (FG a) := by
  let f := fun u => mixtureSum squareTorus a u - mixtureSum triTorus a u
  have hi : IntegrableOn f (Ioi 0) :=
    (integrable_mixtureSum _ ha).sub (integrable_mixtureSum _ ha)
  have hp (u : ℝ) (hu : 0 < u) : 0 < f u := by
    have h := Δθ_strictAnti (mem_Ici.mpr le_rfl) (diffusion_gt hu).le (diffusion_gt hu)
    have hν : 0 < nuDensity a u := by unfold nuDensity; positivity
    have h' := mul_pos (sub_pos.mpr h) hν
    unfold Δθ Δ at h'
    unfold f mixtureSum
    linarith
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hp u hu).le
  rw [Δ, ← integral_mixtureSum squareTorus ha, ← integral_mixtureSum triTorus ha,
    ← integral_sub (integrable_mixtureSum _ ha) (integrable_mixtureSum _ ha)]
  change 0 < ∫ u in Ioi (0 : ℝ), f u
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hi,
      Set.inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support f from
        fun u hu => (hp u hu).ne'), Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- The one-flux square crossing defined in (b2). -/
def b₂ (a : ℝ) := Δθ 1 / Δ (FG a)

theorem b₂_pos {a : ℝ} (ha : 0 ≤ a) : 0 < b₂ a :=
  div_pos (Δθ_pos le_rfl) (Δ_FG_pos ha)

theorem theta_affine (T : Torus) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    theta T (w a b) = theta T (G 1) - b * theta T (FG a) := by
  unfold theta FG
  rw [← tsum_mul_left, ← (summable_G T one_pos).tsum_sub ((summable_FG T ha one_pos).mul_left b)]
  apply tsum_congr
  intro k
  unfold w
  ring

theorem Δ_weight {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Δ (w a b) = (b₂ a - b) * Δ (FG a) := by
  rw [b₂, sub_mul, div_mul_cancel₀ _ (Δ_FG_pos ha).ne', Δ, theta_affine _ ha,
    theta_affine _ ha, Δθ, Δ, Δ]
  ring

theorem square_energy_difference (us : State squareTorus) (ut : State triTorus)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    energy a b us - energy a b ut = (b₂ a - b) * Δ (FG a) := by
  rw [energy_one_flux _ _ us squareTorus_N, energy_one_flux _ _ ut triTorus_N]
  exact Δ_weight ha b

/-- Equality, strict decrease past the crossing, and the reverse comparison
below it hold for arbitrary phase data on the two one-flux tori. -/
theorem square_crossing (us : State squareTorus) (ut : State triTorus)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (energy a b us = energy a b ut ↔ b = b₂ a) ∧
    (energy a b us < energy a b ut ↔ b₂ a < b) ∧
    (energy a b ut < energy a b us ↔ b < b₂ a) := by
  have hp := Δ_FG_pos ha
  refine ⟨?_,?_,?_⟩
  · rw [← sub_eq_zero,square_energy_difference us ut ha,
      mul_eq_zero, or_iff_left hp.ne', sub_eq_zero, eq_comm]
  · rw [← sub_neg,square_energy_difference us ut ha, ← zero_mul (Δ (FG a)),
      mul_lt_mul_iff_left₀ hp, sub_neg]
  · rw [← sub_pos,square_energy_difference us ut ha, mul_pos_iff_of_pos_right hp, sub_pos]

theorem energy_equal_at_b₂ (us : State squareTorus) (ut : State triTorus)
    {a : ℝ} (ha : 0 ≤ a) : energy a (b₂ a) us = energy a (b₂ a) ut :=
  (square_crossing us ut ha _).1.mpr rfl

theorem square_below_triangular (us : State squareTorus) (ut : State triTorus)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b₂ a < b) : energy a b us < energy a b ut :=
  (square_crossing us ut ha _).2.1.mpr hb

end Vortex
