import Vortex.CoreGap

/-!
# Integration of a common rational lower bound

One lower bound for the whole rational family passes through the two
integrals, with the exact moments as coefficients. The same constant
works in the contact limit. No selection of profiles in a function
space is made.
-/

noncomputable section
open SQ SQ.Torus MeasureTheory Set Filter TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open scoped Real Topology
namespace Vortex
variable {T : Torus}

def gapCoefficient (a b : ℝ) :=
  b₁ a * (moment a 1 1 - moment a 1 2) + (b₁ a - b) * moment a 1 0

theorem contact_of_U (u : State T) {c : ℝ}
    (hu : ∀ t : ℝ, 0 < t → t < 1 → c ≤ deficit u (profile (U t))) :
    c ≤ deficit u (G 1) := by
  apply ge_of_tendsto (deficit_contact_limit u)
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1)] with t ht
  exact hu t ht.1 ht.2

theorem dipole_of_U (u : State T) {a c : ℝ} (ha : 0 ≤ a)
    (hu : ∀ t : ℝ, 0 < t → t < 1 → c ≤ deficit u (profile (U t))) :
    c * moment a 1 0 ≤ ∫ z in Ioi (0:ℝ),
      deficit u (profile (U (s z))) * lambdaDensity a 1 z := by
  simp only [moment,pow_zero,one_mul,← integral_const_mul]
  apply integral_mono_ae ((integrableOn_lambdaDensity ha one_pos).const_mul c)
    (deficit_integrable u ha).2
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact mul_le_mul_of_nonneg_right (hu _ (s_pos hz) (s_lt_one hz))
    (lambdaDensity_pos _ one_pos hz).le

theorem dipole_deficit_of_U (u : State T) {a c : ℝ} (ha : 0 ≤ a)
    (hu : ∀ t : ℝ, 0 < t → t < 1 → c ≤ deficit u (profile (U t))) :
    c * moment a 1 0 ≤ deficit u (fun x => F a (Real.sqrt x) * G 1 x) := by
  obtain ⟨v⟩ := state_nonempty triTorus
  have h := dipole_of_U u ha hu
  simp_rw [tri_deficit u v, sub_mul] at h
  rw [integral_sub (integral_profile_U u ha).1 (integral_profile_U v ha).1,
    (integral_profile_U u ha).2, (integral_profile_U v ha).2] at h
  rw [tri_deficit u v]
  exact h

theorem integrate_W (u : State T) {a c : ℝ} (ha : 0 ≤ a)
    (hw : ∀ t : ℝ, 0 < t → t < 1 → c ≤ deficit u (profile (W t))) :
    c * (moment a 1 1 - moment a 1 2) ≤ ∫ z in Ioi (0:ℝ),
      s z * (1-s z) * deficit u (profile (W (s z))) * lambdaDensity a 1 z := by
  have h := integrableOn_moment ha (one_pos : (0:ℝ) < 1)
  rw [moment,moment, ← integral_sub (h 1) (h 2), ← integral_const_mul]
  apply integral_mono_ae (((h 1).sub (h 2)).const_mul c) (deficit_integrable u ha).1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hs := s_pos hz
  have hs' := s_lt_one hz
  have hl := lambdaDensity_pos a (one_pos : (0:ℝ) < 1) hz
  dsimp
  linarith only [mul_le_mul_of_nonneg_right (hw _ hs hs')
    (mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hs'.le)) hl.le)]

/-- Integration step of (basic) and (true), valid also at the endpoint. -/
theorem integrate_gap (u : State T) {a b c : ℝ} (ha : 0 ≤ a) (hb : b ≤ b₁ a)
    (hu : ∀ t : ℝ, 0 < t → t < 1 → c ≤ deficit u (profile (U t)))
    (hw : ∀ t : ℝ, 0 < t → t < 1 → c ≤ deficit u (profile (W t))) :
    gapCoefficient a b * c ≤ energy a b u - theta triTorus (w a b) := by
  rw [deficit_integral u ha, gapCoefficient]
  refine le_trans (le_of_eq ?_) (add_le_add
    (mul_le_mul_of_nonneg_left (integrate_W u ha hw) (b₁_pos ha).le)
    (mul_le_mul_of_nonneg_left (dipole_of_U u ha hu) (sub_nonneg.mpr hb)))
  ring

end Vortex
