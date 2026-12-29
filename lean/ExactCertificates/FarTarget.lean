import ExactCertificates.FarJet
import ExactEnergy.RepulsiveLift

/-!
# Rational and Laguerre targets at and beyond the far cutoff

We use a common degree-ten majorant for the four rational profiles and
the Laguerre correction. The exponential absorbs this majorant starting
at 66. The resulting half-curvature and tail-jet bounds are uniform.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real Vortex Vortex.Repulsive
namespace Far

variable {d a s t ℓ : ℝ}

theorem sigma_small (hd : 1 ≤ d) (hd' : d ≤ 7) : 5/2 ≤ sigma d ∧ sigma d ≤ 25 := by
  have hb : beta ≤ 7/8 := by
    change Spectrum.beta ≤ _
    nlinarith [Spectrum.beta_pos,Spectrum.beta_sq]
  have hl : 8/7 ≤ d / beta := (le_div_iff₀ beta_pos).mpr (by linarith)
  have hu : d / beta ≤ 3500/433 := (div_le_iff₀ beta_pos).mpr (by
    have : 433/500 ≤ beta := Spectrum.beta_bounds.1
    linarith)
  change 5/2 ≤ π * (d/beta - 17/50) ∧ π * (d/beta - 17/50) ≤ 25
  constructor
  · nlinarith [pi_gt_d4]
  · nlinarith [pi_lt_d4]

theorem small_cap (hd : 1 ≤ d) (hd' : d ≤ 7) : cap d ≤ 10^14 := by
  have h₀ := exp_le_exp.mpr (sigma_small hd hd').2
  have h₁ : exp 25 ≤ 3^25 := by
    convert pow_le_pow_left₀ (exp_pos 1).le (exp_one_lt_d9.le.trans
      (by norm_num : (2.7182818286:ℝ) ≤ 3)) 25 using 1
    rw [← exp_nat_mul]
    norm_num
  exact (mul_le_mul (mul_le_mul_of_nonneg_left nodeQ_first.le (by norm_num : (0:ℝ) ≤ 4))
    (h₀.trans h₁) (exp_pos _).le (by norm_num)).trans (by norm_num)

def lag (t : ℝ) := laguerre 10 (2*π*t/beta)

theorem lag_jet (ht : 1 ≤ t) : Jet lag t (10^19*t^10) := by
  have h₀ : |-(2*π/beta)| ≤ 8 := by
    rw [abs_neg,abs_of_nonneg (by have := beta_pos; positivity),div_le_iff₀ beta_pos]
    have : 433/500 ≤ beta := Spectrum.beta_bounds.1
    linarith [pi_lt_d4]
  have h₁ := ((Jet.linear ht).scale (-(2*π/beta))).mono
    (mul_le_mul_of_nonneg_right h₀ (zero_le_one.trans ht))
  let F (j : ℕ) (x : ℝ) := ((10:ℕ).choose j:ℝ) / j.factorial * (-(2*π/beta)*x)^j
  have hF : lag = fun x => ∑ j ∈ Finset.range 11, F j x := by
    funext x
    unfold lag laguerre
    apply Finset.sum_congr rfl
    intro j _
    unfold F
    rw [show -(2*π*x/beta) = -(2*π/beta)*x by ring]
    ring
  have hj (j : ℕ) (hj : j ∈ Finset.range 11) :
      Jet (F j) t (((10:ℕ).choose j:ℝ) * (32*t)^10) := by
    have hh : 1 ≤ (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hh' : 1 ≤ 32*t := by linarith
    apply ((h₁.pow j).scale (((10:ℕ).choose j:ℝ)/j.factorial)).mono
    rw [abs_of_nonneg (by positivity), show 4*(8*t) = 32*t by ring]
    exact mul_le_mul (div_le_self (by positivity) hh)
      (pow_le_pow_right₀ hh' (by have := Finset.mem_range.mp hj; omega : j ≤ 10))
      (pow_nonneg (zero_le_one.trans hh') _) (by positivity)
  rw [hF]
  apply (Jet.sum hj).mono
  rw [← Finset.sum_mul, ← Nat.cast_sum,show 11 = (10:ℕ)+1 by rfl,Nat.sum_range_choose]
  push_cast
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem rational_jets (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 1 ≤ t) :
    Jet (U s) t (600*t^2) ∧ Jet (W s) t (600*t^2) ∧
    Jet (TPlus s) t (600*t^2) ∧ Jet (TMinus s) t (600*t^2) := by
  have hi := inverse_jet hs hs' ht
  have hx := Jet.linear ht
  have h₁ := Jet.constant 1 t
  have hu : Jet (U s) t (4*t*2) := by
    unfold U
    simpa only [← div_eq_mul_inv] using (hx.mul hi)
  refine ⟨hu.mono (by nlinarith), ?_, ?_, ?_⟩
  · have h := ((((hx.sub h₁).pow 2).mul hi).sub (Jet.constant (p s) t))
    unfold W
    simp_rw [div_eq_mul_inv]
    apply h.mono
    rw [abs_one,abs_of_nonneg (p_nonneg hs)]
    nlinarith [p_le_sum hs hs',sq_nonneg (t-1)]
  · have h := (Jet.constant (1/4) t).add ((h₁.sub hx).mul hi)
    unfold TPlus
    simp_rw [div_eq_mul_inv]
    apply h.mono
    norm_num
    nlinarith
  · exact ((Jet.constant (1/20) t).add hu).mono (by norm_num; nlinarith)

/-- A degree-ten polynomial times the excess damping is decreasing in this region. -/
theorem damped_bound (ht : 66 ≤ t) (hd : 5/2 ≤ d) :
    10^23 * t^10 * exp (-d*t) ≤ exp (-t) := by
  have h₀ : 0 < t := by linarith
  have h₁ : t ≤ 66 * exp ((t-66)/10) := by
    linarith [add_one_le_exp ((t-66)/10)]
  have h₂ : t^10 ≤ 66^10 * exp (t-66) := by
    have h := pow_le_pow_left₀ h₀.le h₁ 10
    rw [mul_pow,← exp_nat_mul,show ((10:ℕ):ℝ)*((t-66)/10) = t-66 by push_cast; ring] at h
    exact h
  have h₃ : exp (-99) ≤ (368/1000 : ℝ)^99 := by
    convert pow_le_pow_left₀ (exp_pos (-1)).le
      (exp_neg_one_lt_d9.le.trans (by norm_num : (0.3678794412:ℝ) ≤ 368/1000)) 99 using 1
    rw [← exp_nat_mul]
    norm_num
  have h₄ : (10:ℝ)^23 * 66^10 * exp (-99) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 10^23 * 66^10)).trans (by norm_num)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0:ℝ) ≤ 10^23)) (exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_assoc (_ * (66:ℝ)^10),← exp_add]
  have h₅ : t-66 + -d*t ≤ -99 + -t := by nlinarith
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₅) (by norm_num : (0:ℝ) ≤ 10^23*66^10)).trans ?_
  rw [exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le h₄

def singleTarget (Y : ℝ → ℝ) (ℓ : ℝ) := target 1 1 (fun x => Y x - ℓ * lag x)

theorem singleTarget_restore (Y : ℝ → ℝ) (ℓ x : ℝ) :
    Interpolation.restore (singleTarget Y ℓ) x = profile Y x - ℓ * lagWeight 10 x := by
  rw [singleTarget,restore_target, multiProfile,profile,lagWeight,lag]
  have h := beta_pos
  rw [show 2*π*(beta*x)/beta = 2*π*x by field_simp]
  ring

def ControlledTarget (F : ℝ → ℝ) := ∀ t, 66 ≤ t → Jet F t (exp (-t))

theorem target_bound (hd : 1 ≤ d) (hd' : d ≤ 7) (ha : 0 ≤ a) (ha' : a ≤ 10^14)
    {Y : ℝ → ℝ} (hY : ∀ t, 1 ≤ t → Jet Y t (600*t^2)) : ControlledTarget (target d a Y) := by
  intro t ht
  have ht' : 1 ≤ t := by linarith
  obtain ⟨hl,hu⟩ := sigma_small hd hd'
  have h := ((Jet.damped (by linarith : 0 ≤ sigma d) hu t).scale a).mul (hY t ht')
  refine h.mono (le_trans ?_ (damped_bound ht hl))
  rw [abs_of_nonneg ha]
  have hM : a * (625*exp (-sigma d * t)) ≤ 10^14 * (625*exp (-sigma d*t)) :=
    mul_le_mul_of_nonneg_right ha' (by positivity)
  have hp := pow_le_pow_right₀ ht' (by decide : 2 ≤ 10)
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 600)) (by positivity) (by positivity)
  exact hm.trans (by
    linarith only [mul_nonneg (show 0 ≤ t ^ 10 by positivity) (exp_pos (-sigma d*t)).le])

theorem single_bound (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1)
    {Y : ℝ → ℝ} (hY : ∀ t, 1 ≤ t → Jet Y t (600*t^2)) :
    ControlledTarget (singleTarget Y ℓ) := by
  intro t ht
  have ht' : 1 ≤ t := by linarith
  obtain ⟨hl,hu⟩ := sigma_small (d := 1) le_rfl (by norm_num)
  have hy := (hY t ht').sub ((lag_jet ht').scale ℓ)
  have hy' := hy.mono (show 600*t^2 + |ℓ| * (10^19*t^10) ≤ 2*10^19*t^10 by
    rw [abs_of_nonneg hℓ]
    linarith only [pow_le_pow_right₀ ht' (by decide : 2 ≤ 10), show 0 ≤ t^2 by positivity,
      mul_le_mul_of_nonneg_right hℓ' (show 0 ≤ t^10 by positivity)])
  have h := ((Jet.damped (by linarith : 0 ≤ sigma 1) hu t).scale 1).mul hy'
  refine h.mono (le_trans ?_ (damped_bound ht hl))
  rw [abs_one]
  linarith only [mul_nonneg (show 0 ≤ t ^ 10 by positivity) (exp_pos (-sigma 1*t)).le]

theorem single_profiles (hs : 0 ≤ s) (hs' : s ≤ 1) (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) :
    ControlledTarget (singleTarget (U s) 0) ∧ ControlledTarget (singleTarget (W s) ℓ) :=
  ⟨single_bound le_rfl zero_le_one (fun _ ht => (rational_jets hs hs' ht).1),
    single_bound hℓ hℓ' (fun _ ht => (rational_jets hs hs' ht).2.1)⟩

theorem bilateral_profiles (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 1 ≤ d) (hd' : d ≤ 7) :
    ControlledTarget (target d (upperAmplitude d) (TPlus s)) ∧
    ControlledTarget (target d (lowerAmplitude d) (TMinus s)) := by
  obtain ⟨hp,hp'⟩ := upperAmplitude_bounds hd
  obtain ⟨hm,hm'⟩ := lowerAmplitude_bounds hd
  exact ⟨target_bound hd hd' hp.le (hp'.trans (small_cap hd hd'))
    (fun _ ht => (rational_jets hs hs' ht).2.2.1),
    target_bound hd hd' hm.le (hm'.trans (small_cap hd hd'))
    (fun _ ht => (rational_jets hs hs' ht).2.2.2)⟩

namespace ControlledTarget
variable {F : ℝ → ℝ} (h : ControlledTarget F)
include h

theorem curvature (ht : 66 ≤ t) : |iteratedDeriv 2 F t| / 2 ≤ exp (-66) / 2 :=
  div_le_div_of_nonneg_right (((h t ht).bound _ le_rfl).trans
    (exp_le_exp.mpr (by linarith))) (by norm_num)

theorem tail : Summable (fun m : tailNodes => profileJetNorm F m) ∧
    (∑' m : tailNodes, profileJetNorm F m) ≤ 35 * exp (-88) / (1-exp (-1)) := by
  rw [show (-88:ℝ) = -1*88 by norm_num]
  apply tail_geometric (by norm_num : (0:ℝ) ≤ 35) (by norm_num : (-1:ℝ) < 0)
    (fun _ => jetNorm_nonneg _ _ _)
  intro m
  have hm : (88:ℝ) ≤ m.val := by exact_mod_cast ((tailNodes_iff _).mp m.property).2
  have hj := h m (by linarith)
  have h₀ := hj.bound 0 (by decide)
  have h₁ := hj.bound 1 (by decide)
  rw [iteratedDeriv_zero] at h₀
  rw [iteratedDeriv_one] at h₁
  rw [neg_one_mul]
  exact (profileJetNorm_tail m.property F).trans (by linarith only [h₀,h₁])

end ControlledTarget

end Far
end
end TriangularVortexLattices.ExactCertificates
