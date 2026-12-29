import Vortex.Rational
import Vortex.Scaling

/-!
# Integral decomposition of the dipolar deficit

The spectral measure here is that of the given normalized state. All
exchanges of the infinite sum with the integral have a summable majorant.
The identity holds at every thickness, including zero, for every coupling.
-/
noncomputable section
open SQ MeasureTheory Set Filter TriangularVortexLattices
open SQ.Torus (sk)
open TriangularVortexLattices.ExactCertificates
open scoped Real Topology
namespace Vortex

variable {T : Torus}

private def dipoleTerm (u : State T) (a : ℝ) (k : Label) (z : ℝ) :=
  profile (U (s z)) (sk T k) * q u k * lambdaDensity a 1 z

private lemma dipoleTerm_eq (u : State T) (a : ℝ) (k : Label) (z : ℝ) :
    dipoleTerm u a k z = U (s z) (beta * sk T k) * lambdaDensity a 1 z *
      (G 1 (sk T k) * q u k) := by
  unfold dipoleTerm profile
  ring

private lemma integral_dipoleTerm (u : State T) {a : ℝ} (ha : 0 ≤ a) (k : Label) :
    (∫ z in Ioi (0 : ℝ), dipoleTerm u a k z) =
      F a (Real.sqrt (sk T k)) * G 1 (sk T k) * q u k := by
  rw [F_eq_U_integral_one ha (Real.sqrt_nonneg _),Real.sq_sqrt (sk_nonneg T k)]
  simp_rw [dipoleTerm_eq, integral_mul_const, mul_assoc]

/-- The mixture representation on the entire lattice, including absolute integrability. -/
theorem integral_profile_U (u : State T) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun z => spectrum u (profile (U (s z))) * lambdaDensity a 1 z) (Ioi 0) ∧
    (∫ z in Ioi (0:ℝ), spectrum u (profile (U (s z))) * lambdaDensity a 1 z) = dipole a u := by
  have hi (k : Label) : IntegrableOn (dipoleTerm u a k) (Ioi 0) := by
    rw [funext (dipoleTerm_eq u a k)]
    exact (integrableOn_U ha one_pos (mul_nonneg beta_pos.le (sk_nonneg T k))).mul_const _
  have hs : Summable (fun k => ∫ z in Ioi (0 : ℝ), ‖dipoleTerm u a k z‖) := by
    refine (summable_dipole u ha).congr fun k => ?_
    rw [← integral_dipoleTerm u ha k]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => (Real.norm_of_nonneg ?_).symm
    exact mul_nonneg (mul_nonneg
      (profile_U_nonneg (s_pos hz) (s_lt_one hz).le (sk_nonneg T k)) (q_bounds u k).1)
      (lambdaDensity_pos a one_pos hz).le
  have h := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [integral_dipoleTerm u ha, dipoleTerm, tsum_mul_right] at h
  refine ⟨?_,h.symm⟩
  by_contra hn
  have hh : 0 < dipole a u := dipole_pos u ha
  exact (ne_of_gt hh) (h.trans (integral_undef hn))

theorem integral_profile_W (u : State T) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun z => s z * (1-s z) * spectrum u (profile (W (s z))) *
      lambdaDensity a 1 z) (Ioi 0) ∧
    (∫ z in Ioi (0:ℝ), s z * (1-s z) * spectrum u (profile (W (s z))) * lambdaDensity a 1 z) =
      (b₁ a)⁻¹ * spectrum u (G 1) - dipole a u := by
  have hi := (integral_C_moments ha one_pos).1.mul_const (spectrum u (G 1))
  obtain ⟨hj,hU⟩ := integral_profile_U u ha
  have h :
      (fun z => C v (s z) * lambdaDensity a 1 z * spectrum u (G 1) -
        spectrum u (profile (U (s z))) * lambdaDensity a 1 z) =ᵐ[volume.restrict (Ioi 0)]
      (fun z => s z * (1-s z) * spectrum u (profile (W (s z))) * lambdaDensity a 1 z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [profile_identity u (s_pos hz) (s_lt_one hz)]
    ring
  refine ⟨(hi.sub hj).congr h, ?_⟩
  rw [← integral_congr_ae h, integral_sub hi hj, integral_mul_const, hU, b₁, inv_inv]

theorem energy_integral (u : State T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    energy a b u =
      b₁ a * (∫ z in Ioi (0:ℝ),
        s z * (1-s z) * spectrum u (profile (W (s z))) * lambdaDensity a 1 z) +
      (b₁ a - b) * (∫ z in Ioi (0:ℝ),
        spectrum u (profile (U (s z))) * lambdaDensity a 1 z) := by
  rw [(integral_profile_W u ha).2, (integral_profile_U u ha).2,energy_affine u ha,
    mul_sub, mul_inv_cancel_left₀ (b₁_pos ha).ne']
  ring

def deficit (u : State T) (P : ℝ → ℝ) := spectrum u P - theta triTorus P

lemma tri_deficit (u : State T) (w : State triTorus) (P : ℝ → ℝ) :
    deficit u P = spectrum u P - spectrum w P := by
  simp only [deficit, spectrum, theta, q_one_flux w triTorus_N, mul_one]

theorem deficit_integrable (u : State T) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun z => s z * (1-s z) * deficit u (profile (W (s z))) *
      lambdaDensity a 1 z) (Ioi 0) ∧
    IntegrableOn (fun z => deficit u (profile (U (s z))) * lambdaDensity a 1 z) (Ioi 0) := by
  obtain ⟨w⟩ := state_nonempty triTorus
  simp_rw [tri_deficit u w, mul_sub _ (spectrum u _) (spectrum w _),
    sub_mul (_ * spectrum u _) (_ * spectrum w _), sub_mul (spectrum u _) (spectrum w _)]
  exact ⟨(integral_profile_W u ha).1.sub (integral_profile_W w ha).1,
    (integral_profile_U u ha).1.sub (integral_profile_U w ha).1⟩

/-- Equation preceding (basic), as an exact identity of two signed integrals. -/
theorem deficit_integral (u : State T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    energy a b u - theta triTorus (w a b) =
      b₁ a * (∫ z in Ioi (0:ℝ),
        s z * (1-s z) * deficit u (profile (W (s z))) * lambdaDensity a 1 z) +
      (b₁ a - b) * (∫ z in Ioi (0:ℝ),
        deficit u (profile (U (s z))) * lambdaDensity a 1 z) := by
  obtain ⟨w⟩ := state_nonempty triTorus
  rw [← energy_one_flux a b w triTorus_N, energy_integral u ha, energy_integral w ha]
  simp_rw [tri_deficit u w, mul_sub _ (spectrum u _) (spectrum w _),
    sub_mul (_ * spectrum u _) (_ * spectrum w _), sub_mul (spectrum u _) (spectrum w _)]
  rw [integral_sub (integral_profile_W u ha).1 (integral_profile_W w ha).1,
    integral_sub (integral_profile_U u ha).1 (integral_profile_U w ha).1]
  ring

theorem deficit_contact_limit (u : State T) :
    Tendsto (fun c => deficit u (profile (U c))) (𝓝[>] (0:ℝ)) (𝓝 (deficit u (G 1))) := by
  obtain ⟨w⟩ := state_nonempty triTorus
  simp_rw [tri_deficit u w]
  simpa only [sub_sub_sub_cancel_right] using (profile_U_tendsto u).sub (profile_U_tendsto w)

end Vortex
