import ExactFourier.Basis
import ExactFourier.Jacobi

/-!
# Entire lowest-Landau-level functions on one-flux tori

For an oriented basis `(a,b)` of area one the odd Jacobi product has parameter
`b/a`. The holomorphic factor `exp(π conj(a) z²/(2a))` puts it in the magnetic
gauge of `SQ.magTrans`. It is anti-periodic under both generators in that gauge.
-/

open Complex

set_option maxHeartbeats 1000000
open scoped Real ComplexConjugate

namespace SQ

noncomputable section

/-- Periods for which the magnetic translation is a unit scalar. -/
def magneticPeriods (u : ℂ → ℂ) : AddSubgroup ℂ where
  carrier := {a | ∃ c : ℂ, ‖c‖ = 1 ∧ magTrans a u = c • u}
  zero_mem' := ⟨1, norm_one, by rw [one_smul, magTrans_zero_left]⟩
  add_mem' := by
    rintro a b ⟨c, hc, ha⟩ ⟨d, hd, hb⟩
    refine ⟨(Complex.exp (π * I * (crs a b : ℂ)))⁻¹ * (d * c), ?_, ?_⟩
    · rw [norm_mul, norm_inv, norm_mul, hc, hd, Complex.norm_exp]
      simp
    · funext z
      have he := magTrans_magTrans a b u z
      rw [hb, magTrans_smul, ha, smul_smul, Pi.smul_apply, smul_eq_mul] at he
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, he,
        inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  neg_mem' := by
    rintro a ⟨c, hc, ha⟩
    refine ⟨c⁻¹, by rw [norm_inv, hc, inv_one], ?_⟩
    funext z
    have he := magTrans_magTrans (-a) a u z
    have ha' : crs (-a) a = 0 := by simp [crs]; ring
    rw [ha, magTrans_smul, Pi.smul_apply, smul_eq_mul, ha', Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_mul, neg_add_cancel, magTrans_zero_left] at he
    have hc' : c ≠ 0 := by intro h; simp [h] at hc
    rw [Pi.smul_apply, smul_eq_mul, ← he, inv_mul_cancel_left₀ hc']

lemma quasiPeriodic_of_generators {ω : Module.Basis (Fin 2) ℝ ℂ} {u : ℂ → ℂ}
    (ha : ω 0 ∈ magneticPeriods u) (hb : ω 1 ∈ magneticPeriods u) :
    QuasiPeriodic ω u := by
  intro k
  have he : clat ω k ∈ magneticPeriods u := by
    unfold clat
    simpa only [zsmul_eq_mul] using (magneticPeriods u).add_mem
      ((magneticPeriods u).zsmul_mem ha (k 0)) ((magneticPeriods u).zsmul_mem hb (k 1))
  obtain ⟨c, hc, h⟩ := he
  exact ⟨c, hc, congrFun h⟩

/-- Vanishing and order one for the entire factor. -/
def SimpleVortex (u : ℂ → ℂ) (z : ℂ) : Prop :=
  u z = 0 ∧ deriv (hf u) z ≠ 0

lemma hf_smul (c : ℂ) (u : ℂ → ℂ) : hf (c • u) = fun z => c * hf u z := by
  funext z
  simp [hf, mul_assoc]

lemma SimpleVortex.smul {u : ℂ → ℂ} {z c : ℂ} (h : SimpleVortex u z)
    (hu : IsLLL u) (hc : c ≠ 0) : SimpleVortex (c • u) z := by
  refine ⟨by simp [h.1], ?_⟩
  rw [hf_smul, (((show Differentiable ℂ (hf u) from hu) z).hasDerivAt.const_mul c).deriv]
  exact mul_ne_zero hc h.2

lemma SimpleVortex.magTrans {u : ℂ → ℂ} {z : ℂ} (h : SimpleVortex u z)
    (hu : IsLLL u) (a : ℂ) : SimpleVortex (SQ.magTrans a u) (a + z) := by
  refine ⟨by simp [magTrans_apply, h.1], ?_⟩
  have hh : hf (SQ.magTrans a u) = fun w => hf u (w - a) *
      Complex.exp (π * conj a * w - π * (‖a‖ : ℂ) ^ 2 / 2) := funext (hf_magTrans a u)
  have hd : Differentiable ℂ (hf u) := hu
  have hf' : HasDerivAt (fun x : ℂ => hf u (x - a)) (deriv (hf u) (a + z - a) * 1) (a + z) :=
    HasDerivAt.comp (a + z) (h := fun x : ℂ => x - a) (h₂ := hf u)
      (hd _).hasDerivAt ((hasDerivAt_id' (a + z)).sub_const a)
  have hg := (((hasDerivAt_id' (a + z)).const_mul (π * conj a)).sub_const
      (π * (‖a‖ : ℂ) ^ 2 / 2)).cexp
  have H : hf u z = 0 := by simp [hf, h.1]
  rw [hh]
  have he := (hf'.mul hg).deriv
  simp only [Pi.mul_def, add_sub_cancel_left, H, zero_mul, add_zero, mul_one] at he
  rw [he]
  exact mul_ne_zero h.2 (Complex.exp_ne_zero _)

namespace Torus

/-- All zeros are simple and their set is exactly one translate of the period lattice. -/
def SimpleZeros (S : Torus) (c : ℂ) (u : ℂ → ℂ) : Prop :=
  (∀ z, u z = 0 ↔ ∃ k, z = c + S.lat k) ∧
  ∀ k, deriv (hf u) (c + S.lat k) ≠ 0

variable {T : Torus} {c : ℂ} {u : ℂ → ℂ}

lemma SimpleZeros.vortex (h : T.SimpleZeros c u) (k : Fin 2 → ℤ) :
    SimpleVortex u (c + T.lat k) := ⟨(h.1 _).mpr ⟨k, rfl⟩, h.2 k⟩

lemma SimpleZeros.ne_zero (h : T.SimpleZeros c u) : u ≠ 0 := by
  intro he
  have hh := h.2 0
  rw [he, show hf 0 = (fun _ => 0) by funext z; simp [hf], deriv_const] at hh
  exact hh rfl

lemma SimpleZeros.smul (h : T.SimpleZeros c u) (hu : IsLLL u) {d : ℂ} (hd : d ≠ 0) :
    T.SimpleZeros c (d • u) := by
  refine ⟨fun z => ?_, fun k => ((h.vortex k).smul hu hd).2⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hd, h.1]

lemma SimpleZeros.magTrans (h : T.SimpleZeros c u) (hu : IsLLL u) (a : ℂ) :
    T.SimpleZeros (a + c) (SQ.magTrans a u) := by
  constructor
  · intro z
    rw [magTrans_apply, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), h.1]
    refine exists_congr fun k => ?_
    rw [sub_eq_iff_eq_add]
    rw [add_comm _ a, add_assoc]
  · intro k
    rw [add_assoc]
    exact ((h.vortex k).magTrans hu a).2

/-- The ratio of a positive basis belongs to the upper half plane. -/
lemma ratio_im_pos (T : Torus) : 0 < (T.ω 1 / T.ω 0).im := by
  have h : 0 < crs (T.ω 0) (T.ω 1) := by rw [T.area]; exact_mod_cast T.N_pos
  have h' : 0 < Complex.normSq (T.ω 0) := Complex.normSq_pos.mpr (T.ω.ne_zero _)
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ h'
  simp only [crs, mul_im, conj_re, conj_im] at h
  linarith

/-- The vortex centered at zero, before adjusting its phase and norm. -/
def thetaWave (T : Torus) (z : ℂ) : ℂ :=
  Complex.exp (π * conj (T.ω 0) * z ^ 2 / (2 * T.ω 0)) *
    Jacobi.odd (T.ω 1 / T.ω 0) (z / T.ω 0) * (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ)

lemma hf_thetaWave (T : Torus) (z : ℂ) :
    hf T.thetaWave z = Complex.exp (π * conj (T.ω 0) * z ^ 2 / (2 * T.ω 0)) *
      Jacobi.odd (T.ω 1 / T.ω 0) (z / T.ω 0) := by
  rw [hf, thetaWave, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, Complex.ofReal_one, mul_one]

lemma isLLL_thetaWave (T : Torus) : IsLLL T.thetaWave := by
  change Differentiable ℂ (hf T.thetaWave)
  rw [funext T.hf_thetaWave]
  exact (show Differentiable ℂ (fun z : ℂ =>
      Complex.exp (π * conj (T.ω 0) * z ^ 2 / (2 * T.ω 0))) by fun_prop).mul
    ((Jacobi.differentiable_odd T.ratio_im_pos).comp (differentiable_id.div_const _))

lemma thetaWave_origin (T : Torus) : SimpleVortex T.thetaWave 0 := by
  have hd := Jacobi.differentiable_odd T.ratio_im_pos
  have he : HasDerivAt (fun x : ℂ => Jacobi.odd (T.ω 1 / T.ω 0) (x / T.ω 0))
      (deriv (Jacobi.odd (T.ω 1 / T.ω 0)) (0 / T.ω 0) * (1 / T.ω 0)) 0 :=
    HasDerivAt.comp 0 (h := fun x : ℂ => x / T.ω 0) (h₂ := Jacobi.odd (T.ω 1 / T.ω 0))
      (hd _).hasDerivAt ((hasDerivAt_id' (0 : ℂ)).div_const (T.ω 0))
  have hg : Differentiable ℂ (fun z : ℂ =>
      Complex.exp (π * conj (T.ω 0) * z ^ 2 / (2 * T.ω 0))) := by fun_prop
  refine ⟨by simp [thetaWave, Jacobi.odd_zero T.ratio_im_pos], ?_⟩
  have h := ((hg 0).hasDerivAt.mul he).deriv
  simp only [Pi.mul_def, zero_div, Jacobi.odd_zero T.ratio_im_pos, mul_zero,
    zero_add] at h
  rw [funext T.hf_thetaWave, h]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Jacobi.deriv_odd_zero_ne T.ratio_im_pos)
    (one_div_ne_zero (T.ω.ne_zero _)))

lemma thetaWave_zero_mem {z : ℂ} (hz : T.thetaWave z = 0) : ∃ k, z = T.lat k := by
  have h₀ : (Real.exp (-(π * ‖z‖ ^ 2 / 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [thetaWave, mul_eq_zero, or_iff_left h₀, mul_eq_zero,
    or_iff_right (Complex.exp_ne_zero _)] at hz
  obtain ⟨m, n, hn⟩ := Jacobi.odd_zero_mem T.ratio_im_pos hz
  refine ⟨![m,n], ?_⟩
  change z = (m : ℂ) * T.ω 0 + (n : ℂ) * T.ω 1
  have ha := T.ω.ne_zero 0
  field_simp at hn
  linear_combination hn

private lemma magTrans_neg_of_hf {a : ℂ}
    (h : ∀ z, hf u (z - a) * Complex.exp (π * conj a * z - π * (‖a‖ : ℂ) ^ 2 / 2) =
      -hf u z) : magTrans a u = -u := by
  funext z
  rw [Pi.neg_apply, eq_hf (magTrans a u), hf_magTrans, h, eq_hf u z, neg_mul]

lemma thetaWave_period_zero (T : Torus) : magTrans (T.ω 0) T.thetaWave = -T.thetaWave := by
  apply magTrans_neg_of_hf
  intro z
  have ha := T.ω.ne_zero 0
  rw [hf_thetaWave, hf_thetaWave, sub_div, div_self ha, Jacobi.odd_sub_one,
    ← Complex.conj_mul']
  have h : Complex.exp (π * conj (T.ω 0) * (z - T.ω 0) ^ 2 / (2 * T.ω 0)) *
      Complex.exp (π * conj (T.ω 0) * z - π * (conj (T.ω 0) * T.ω 0) / 2) =
      Complex.exp (π * conj (T.ω 0) * z ^ 2 / (2 * T.ω 0)) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  rw [← h]
  ring

lemma thetaWave_period_one (hT : T.N = 1) : magTrans (T.ω 1) T.thetaWave = -T.thetaWave := by
  apply magTrans_neg_of_hf
  intro z
  have ha := T.ω.ne_zero 0
  have hcr : conj (T.ω 0) * T.ω 1 - conj (T.ω 1) * T.ω 0 = 2 * I := by
    have h := Complex.sub_conj (conj (T.ω 0) * T.ω 1)
    rw [map_mul, conj_conj, mul_comm (T.ω 0)] at h
    change _ = ((2 * crs (T.ω 0) (T.ω 1) : ℝ) : ℂ) * I at h
    simpa only [T.area, hT, Nat.cast_one, mul_one, ofReal_ofNat] using h
  rw [hf_thetaWave, hf_thetaWave, sub_div, Jacobi.odd_sub_tau T.ratio_im_pos, ← Complex.conj_mul']
  have h : Complex.exp (π * conj (T.ω 0) * (z - T.ω 1) ^ 2 / (2 * T.ω 0)) *
      Complex.exp (π * I * (2 * (z / T.ω 0) - T.ω 1 / T.ω 0)) *
      Complex.exp (π * conj (T.ω 1) * z - π * (conj (T.ω 1) * T.ω 1) / 2) =
      Complex.exp (π * conj (T.ω 0) * z ^ 2 / (2 * T.ω 0)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp
    linear_combination (T.ω 1 - 2 * z) * hcr
  rw [← h]
  ring

lemma thetaWave_quasiPeriodic (hT : T.N = 1) : QuasiPeriodic T.ω T.thetaWave := by
  apply quasiPeriodic_of_generators
  · exact ⟨-1, by simp, by rw [T.thetaWave_period_zero, neg_one_smul]⟩
  · exact ⟨-1, by simp, by rw [thetaWave_period_one hT, neg_one_smul]⟩

lemma thetaWave_simpleZeros (hT : T.N = 1) : T.SimpleZeros 0 T.thetaWave := by
  have h : ∀ k, SimpleVortex T.thetaWave (T.lat k) := by
    intro k
    obtain ⟨d, hd, he⟩ := thetaWave_quasiPeriodic hT k
    have htrans : magTrans (T.lat k) T.thetaWave = d • T.thetaWave := funext he
    have hv := T.thetaWave_origin.magTrans T.isLLL_thetaWave (T.lat k)
    rw [add_zero] at hv
    have hd' : d⁻¹ ≠ 0 := inv_ne_zero (by intro he; simp [he] at hd)
    have hs := hv.smul (isLLL_magTrans _ T.isLLL_thetaWave) hd'
    rwa [htrans, inv_smul_smul₀ (by intro he; simp [he] at hd)] at hs
  simp only [SimpleZeros, zero_add]
  exact ⟨fun _ => ⟨thetaWave_zero_mem, by rintro ⟨k,rfl⟩; exact (h k).1⟩, fun k => (h k).2⟩

end Torus
end
end SQ
