import ExactIntegration.SquareProfile

/-!
# Quadratic remainders for the two comparison profiles

For each shell with scaled index t, U is the geometric fraction with
ratio u(t−1)/t. The slope has modulus at most one on both lattices,
so the exact quadratic remainder is dominated by a Gaussian times a
linear polynomial. This yields the derivative at zero and a uniform
remainder estimate without interchanging derivatives and sums.
-/

noncomputable section

open SQ SQ.Torus Real Set Filter Topology
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates
namespace Vortex

structure QuadraticAtZero (f : ℝ → ℝ) (d L : ℝ) : Prop where
  nonneg : 0 ≤ L
  at_zero : f 0 = 1
  error : ∀ u ∈ Ioc (0:ℝ) 1, |f u - 1 - d*u| ≤ L * u^2

theorem QuadraticAtZero.hasDeriv {f : ℝ → ℝ} {d L : ℝ} (h : QuadraticAtZero f d L) :
    HasDerivWithinAt f d (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Ici (0:ℝ) \ {0} = Ioi 0 by ext u; simp [lt_iff_le_and_ne,ne_comm]]
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
    (g := fun u => L*u)
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with u hu
    have hu' : 0 < u := hu.1
    rw [Real.dist_eq,slope_def_field,h.at_zero,sub_zero,div_sub' hu'.ne',mul_comm u d,
      abs_div,abs_of_pos hu',div_le_iff₀ hu']
    nlinarith [h.error u hu]
  · have hid : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hid.const_mul L

theorem C_quadratic : QuadraticAtZero (C v) (v-1-p 0) 1 := by
  refine ⟨zero_le_one,by simp [C],?_⟩
  intro u hu
  have hp := p_le_sum hu.1.le hu.2
  have h₁ : 0 ≤ C v u - 1 - (v-1-p 0)*u := by
    unfold C p
    ring_nf
    have h := hu.1
    positivity
  have h₂ : p 0 ≤ p u := by
    have h := hu.1
    unfold p
    apply sub_nonneg.mp
    ring_nf
    positivity
  rw [abs_of_nonneg h₁,C]
  linarith [mul_le_mul_of_nonneg_left h₂ hu.1.le,
    mul_le_mul_of_nonneg_left hp (sq_nonneg u),sq_nonneg u]

def shellSlope (t : ℝ) := (t - 1) / t

private theorem U_expansion {u t : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ t) :
    U u t - U 0 t - shellSlope t * u = shellSlope t ^ 2 * U u t * u^2 := by
  rcases ht.eq_or_lt with h | h
  · simp [← h,U,shellSlope]
  have hd := D_pos hu.1 hu.2 h.le
  rw [show U 0 t = 1 by simp [U,D,h.ne']]
  unfold U shellSlope
  field_simp
  unfold D
  ring

open SquareBounds SquareBounds.Shape

private theorem slope_abs_le (B : Shape) (k : Label) :
    |shellSlope (beta * sk (cell B) k)| ≤ 1 := by
  rw [site_scale]
  by_cases hk : site B k = 0
  · simp [hk,shellSlope]
  have h₁ : (1 : ℝ) ≤ site B k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have h₂ : (1:ℝ)/2 ≤ scale B := by
    cases B
    · rw [scale]; linarith [beta_enclosure.1]
    · norm_num [scale]
  have h₃ : (1:ℝ)/2 ≤ scale B * site B k :=
    h₂.trans (le_mul_of_one_le_right (by linarith) h₁)
  have hp : 0 < scale B * site B k := by linarith
  rw [shellSlope,abs_div,abs_of_pos hp,div_le_one hp,abs_le]
  constructor <;> linarith

private theorem theta_U_zero (T : Torus) :
    theta T (profile (U 0)) = theta T (G 1) - 1 := by
  rw [theta_tail T one_pos]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · simp [hk,profile]
  simp [hk,profile,U,D,(mul_pos beta_pos (sk_pos T hk)).ne']

private theorem summable_U_zero (T : Torus) :
    Summable (fun k => profile (U 0) (sk T k)) := by
  refine Summable.of_norm_bounded (summable_G T one_pos) ?_
  intro k
  by_cases hk : k = 0
  · simp [hk,profile]
  simp [profile,U,D,(mul_pos beta_pos (sk_pos T hk)).ne',Real.norm_of_nonneg (G_pos _ _).le]

private theorem summable_slope (B : Shape) :
    Summable (fun k => profile shellSlope (sk (cell B) k)) := by
  refine Summable.of_norm_bounded (summable_G (cell B) one_pos) ?_
  intro k
  rw [profile,norm_mul,Real.norm_of_nonneg (G_pos _ _).le,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (G_pos _ _).le (slope_abs_le B k)

def thetaMajor (B : Shape) : ℝ :=
  theta (cell B) (G 1) + beta * theta (cell B) (fun x => x * G 1 x)

private theorem theta_expansion (B : Shape) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    |theta (cell B) (profile (U u)) - (theta (cell B) (G 1) - 1)
      - theta (cell B) (profile shellSlope) * u| ≤ thetaMajor B * u^2 := by
  have hT : (cell B).N = 1 := by cases B <;> rfl
  have hU := summable_U_theta _ hT hu
  have h₀ := summable_U_zero (cell B)
  have h₁ := (summable_slope B).mul_right u
  have hM := (summable_G (cell B) one_pos).add
    ((summable_x_G (cell B) one_pos).mul_left beta)
  have hsum := (hU.sub h₀).sub h₁
  rw [← theta_U_zero]
  unfold thetaMajor theta
  rw [← tsum_mul_right,← hU.tsum_sub h₀,← (hU.sub h₀).tsum_sub h₁,← Real.norm_eq_abs,
    ← tsum_mul_left,← (summable_G (cell B) one_pos).tsum_add
      ((summable_x_G (cell B) one_pos).mul_left beta),← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans (hsum.norm.tsum_le_tsum ?_
    (hM.mul_right (u^2)))
  intro k
  let x := sk (cell B) k
  have hx : 0 ≤ x := sk_nonneg _ _
  have ht := mul_nonneg beta_pos.le hx
  have hg := G_pos 1 x
  have he : profile (U u) x - profile (U 0) x - profile shellSlope x * u =
      G 1 x * (shellSlope (beta*x)^2 * U u (beta*x)) * u^2 := by
    unfold profile
    linear_combination G 1 x * U_expansion hu ht
  have hq : shellSlope (beta*x)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (slope_abs_le B k) 2
  obtain ⟨hp,hl⟩ := U_bounds hu.1 hu.2 ht
  have hle := hl.trans (max_le (le_add_of_nonneg_right ht) (le_add_of_nonneg_left zero_le_one))
  have hpos : 0 ≤ G 1 x * (shellSlope (beta*x)^2 * U u (beta*x)) * u^2 := by positivity
  rw [he,Real.norm_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left hp hq).trans hle) hg.le).trans_eq (by unfold x; ring)) (sq_nonneg _)

theorem HΔ_zero : HΔ 0 = 1 := by
  rw [HΔ,Δ,theta_U_zero,theta_U_zero,sub_sub_sub_cancel_right]
  exact div_self (Δθ_pos le_rfl).ne'

def HΔSlope : ℝ := Δ (profile shellSlope) / Δθ 1

def HΔMajor : ℝ := (|thetaMajor square| + |thetaMajor triangle|) / Δθ 1

theorem HΔ_quadratic : QuadraticAtZero HΔ HΔSlope HΔMajor := by
  have hp := Δθ_pos (le_refl (1:ℝ))
  refine ⟨div_nonneg (by positivity) hp.le,HΔ_zero,?_⟩
  intro u hu
  let e (B : Shape) := theta (cell B) (profile (U u)) - (theta (cell B) (G 1) - 1)
      - theta (cell B) (profile shellSlope) * u
  have he : HΔ u - 1 - HΔSlope * u = (e square - e triangle) / Δθ 1 := by
    rw [HΔ,HΔSlope]
    field_simp
    simp only [e,cell,Δθ,Δ]
    ring
  rw [he,abs_div,abs_of_pos hp,HΔMajor,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sub _ _).trans ?_
  rw [add_mul]
  exact add_le_add ((theta_expansion square hu).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))
    ((theta_expansion triangle hu).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))

end Vortex
