import Vortex.Bilateral
import ExactIntegration.Window
import ExactIntegration.Comparison

/-!
# The two rational profiles for the repulsive problem

The triangular lattice sum is an integral against its counting measure.
Both this measure and the direct Fourier measure integrate a Gaussian
times a linear polynomial, uniformly dominating the basic rational
profile. The two endpoint profiles follow by linearity.
-/

noncomputable section
open SQ SQ.Torus MeasureTheory Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open scoped Real ENNReal

namespace Vortex

variable {T : Torus} {K : ℕ} {d t : ℝ} {μ : Measure ℂ}

def TPlus (s t : ℝ) := 1 / 4 + (1-t) / D s t

def TMinus (s t : ℝ) := 1 / 20 + U s t

def multiProfile (d : ℝ) (Y : ℝ → ℝ) (x : ℝ) := G d x * Y (beta*x)

def multiDeficit (X : Fin K → State T) (g : ℝ → ℝ) :=
  (∫ z, radialTest g z ∂directMeasure X K) - theta triTorus g

lemma TPlus_identity {x : ℝ} (ht : 0 < t) (ht' : t < 1) (hx : 0 ≤ x) :
    t * TPlus t x = 1 + t/4 - U t x := by
  have hd := (D_pos ht ht'.le hx).ne'
  unfold TPlus U
  field_simp
  unfold D
  ring

namespace Repulsive

def triangularMeasure := atoms (freq triTorus) (fun _ => 1)

instance : SFinite triangularMeasure := by
  unfold triangularMeasure atoms
  infer_instance

lemma theta_integral (g : ℝ → ℝ) :
    theta triTorus g = ∫ z, radialTest g z ∂triangularMeasure := by
  rw [triangularMeasure,atoms,integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp [theta,radialTest,freq_norm,sk]

def major (d x : ℝ) := G d x * (1 + beta*x)

lemma triangular_major (hd : 0 < d) :
    Integrable (radialTest (major d)) triangularMeasure := by
  refine (atoms_integral (freq triTorus) (fun _ => 1) (fun _ => zero_le_one)
    (radialTest (major d)) ?_).1
  refine ((summable_G triTorus hd).add ((summable_x_G triTorus hd).mul_left beta)).congr ?_
  intro k
  simp only [radialTest,major,freq_norm,sk]
  ring

lemma direct_major (X : Fin K → State T) (hK : 0 < K) :
    Integrable (radialTest (major K)) (directMeasure X K) := by
  have h : Summable (fun k => major K (sk T k / K)) := by
    refine ((summable_G T one_pos).add ((summable_x_G T one_pos).mul_left (beta / K))).congr ?_
    intro k
    have he : G K (sk T k / K) = G 1 (sk T k) := by
      unfold G
      rw [mul_assoc,mul_div_cancel₀ _ (by positivity),mul_one]
    rw [major,he]
    ring
  refine (direct_integral X (by positivity : (0:ℝ) < K) (major K) ?_).1
  apply Summable.of_norm_bounded (h.norm.mul_right ((K:ℝ)^2))
  intro k
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_totalAmp_le X k) 2)
    (norm_nonneg _)

lemma gauss (hm : Integrable (radialTest (major d)) μ) :
    Integrable (radialTest (G d)) μ := by
  apply hm.mono'
  · unfold radialTest G
    fun_prop
  filter_upwards with z
  unfold radialTest major
  rw [Real.norm_of_nonneg (G_pos _ _).le]
  exact le_mul_of_one_le_right (G_pos _ _).le
    (le_add_of_nonneg_right (mul_nonneg beta_pos.le (sq_nonneg _)))

lemma U_bound (ht : 0 < t) (ht' : t < 1) (d : ℝ) (z : ℂ) :
    ‖radialTest (multiProfile d (U t)) z‖ ≤ radialTest (major d) z := by
  have hx := mul_nonneg beta_pos.le (sq_nonneg ‖z‖)
  obtain ⟨h₁,h₂⟩ := U_bounds ht ht'.le hx
  unfold radialTest multiProfile major
  rw [Real.norm_of_nonneg (mul_nonneg (G_pos _ _).le h₁)]
  exact mul_le_mul_of_nonneg_left (h₂.trans
    (max_le (le_add_of_nonneg_right hx) (le_add_of_nonneg_left zero_le_one))) (G_pos _ _).le

lemma profileU (hm : Integrable (radialTest (major d)) μ) (ht : 0 < t) (ht' : t < 1) :
    Integrable (radialTest (multiProfile d (U t))) μ := by
  apply hm.mono' _ (Filter.Eventually.of_forall (U_bound ht ht' d))
  unfold radialTest multiProfile G U D
  fun_prop

lemma plus_identity (d : ℝ) (ht : 0 < t) (ht' : t < 1) (z : ℂ) :
    t * radialTest (multiProfile d (TPlus t)) z =
      (1 + t/4) * radialTest (G d) z - radialTest (multiProfile d (U t)) z := by
  unfold radialTest multiProfile
  rw [mul_left_comm t, TPlus_identity ht ht' (mul_nonneg beta_pos.le (sq_nonneg _))]
  ring

lemma minus_identity (d t : ℝ) (z : ℂ) :
    radialTest (multiProfile d (TMinus t)) z =
      1 / 20 * radialTest (G d) z + radialTest (multiProfile d (U t)) z := by
  unfold radialTest multiProfile TMinus
  ring

lemma plus (hm : Integrable (radialTest (major d)) μ) (ht : 0 < t) (ht' : t < 1) :
    Integrable (radialTest (multiProfile d (TPlus t))) μ := by
  have hi := (((gauss hm).const_mul (1 + t/4)).sub (profileU hm ht ht')).const_mul t⁻¹
  apply hi.congr
  filter_upwards with z
  change t⁻¹ * ((1 + t/4) * radialTest (G d) z - radialTest (multiProfile d (U t)) z) = _
  rw [← plus_identity d ht ht',inv_mul_cancel_left₀ ht.ne']

lemma minus (hm : Integrable (radialTest (major d)) μ) (ht : 0 < t) (ht' : t < 1) :
    Integrable (radialTest (multiProfile d (TMinus t))) μ := by
  exact (((gauss hm).const_mul (1/20)).add (profileU hm ht ht')).congr
    (Filter.Eventually.of_forall (fun z => (minus_identity _ _ z).symm))

end Repulsive

open Repulsive

theorem integrable_multiProfile_TPlus (X : Fin K → State T) (hK : 0 < K)
    (ht : 0 < t) (ht' : t < 1) :
    Integrable (radialTest (multiProfile K (TPlus t))) (directMeasure X K) :=
  plus (direct_major X hK) ht ht'

theorem integrable_multiProfile_TMinus (X : Fin K → State T) (hK : 0 < K)
    (ht : 0 < t) (ht' : t < 1) :
    Integrable (radialTest (multiProfile K (TMinus t))) (directMeasure X K) :=
  minus (direct_major X hK) ht ht'

end Vortex
end
