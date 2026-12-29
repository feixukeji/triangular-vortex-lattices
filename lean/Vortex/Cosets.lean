import Vortex.Duality
import ExactEnergy.Multi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The phase-dependent reciprocal cosets

The representative is fixed to be zero for equal phases. For distinct
phases no representative can hit the origin. The mixed Fourier mass there
is computed using the actual cell inner product.
-/
open SQ SQ.Torus MeasureTheory
open scoped Real ComplexConjugate Classical ENNReal InnerProductSpace
noncomputable section
namespace Vortex

variable {T : Torus} {K : ℕ}

def phaseShift (u v : State T) : ℂ :=
  if u.phase.χ = v.phase.χ then 0 else (exists_kappa u.phase v.phase).choose

lemma phaseShift_spec (u v : State T) (m : Label) :
    v.phase.χ m = u.phase.χ m *
      Complex.exp (2 * π * Complex.I * (crs (T.lat m) (phaseShift u v) : ℂ)) := by
  unfold phaseShift
  split
  next h => simp [h,crs]
  next => exact (exists_kappa u.phase v.phase).choose_spec m

def mixedAmp (u v : State T) (k : Label) :=
  A12 (phaseShift u v) (phaseShift_spec u v) u.u v.u k

def mixedFreq (u v : State T) (k : Label) :=
  -Complex.I * (phaseShift u v + T.ak k)

theorem mixedFreq_zero_iff (u v : State T) (k : Label) :
    mixedFreq u v k = 0 ↔ u.phase.χ = v.phase.χ ∧ k = 0 := by
  have he (h : u.phase.χ = v.phase.χ) : phaseShift u v = 0 := by simp [phaseShift,h]
  rw [mixedFreq,mul_eq_zero,or_iff_right (neg_ne_zero.mpr Complex.I_ne_zero)]
  constructor
  · intro hk
    have hp : u.phase.χ = v.phase.χ := by
      funext m
      have h := congrArg (crs (T.lat m)) hk
      rw [crs_add_right,crs_lat_ak,show crs (T.lat m) 0 = 0 by simp [crs]] at h
      have hv : crs (T.lat m) (phaseShift u v) = -(det2 m k : ℝ) := eq_neg_of_add_eq_zero_left h
      rw [phaseShift_spec u v, hv, show 2 * π * Complex.I *
          ((-(det2 m k : ℝ) : ℝ) : ℂ) = ((-det2 m k : ℤ) : ℂ) * (2 * π * Complex.I) by
            push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he hp, zero_add] at hk
    exact ⟨hp,ak_inj T (hk.trans T.ak_zero.symm)⟩
  · rintro ⟨hp,rfl⟩
    rw [he hp,ak_zero,zero_add]

def overlap (u v : State T) : ℂ := T.avg (fun z => conj (v.u.fn z) * u.u.fn z)

lemma overlap_self (u : State T) : overlap u u = 1 := by
  change ⟪u.u,u.u⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K, u.unit]
  simp

theorem mixedAmp_zero (u v : State T) (h : u.phase.χ = v.phase.χ) :
    mixedAmp u v 0 = overlap u v := by
  change T.avg (fun z => conj (v.u.fn z) * magTrans (phaseShift u v + T.ak 0) u.u.fn z) = _
  rw [show phaseShift u v = 0 by simp [phaseShift,h], ak_zero, zero_add, magTrans_zero_left]
  rfl

/-- The measure of a countable family of nonnegative weighted atoms. -/
def atoms {ι : Type*} (x : ι → ℂ) (p : ι → ℝ) : Measure ℂ :=
  Measure.sum fun k => ENNReal.ofReal (p k) • Measure.dirac (x k)

lemma atoms_integral {ι : Type*} [Countable ι] (x : ι → ℂ) (p : ι → ℝ)
    (hp : ∀ k, 0 ≤ p k) (f : ℂ → ℝ) (hs : Summable fun k => f (x k) * p k) :
    Integrable f (atoms x p) ∧ (∫ y, f y ∂atoms x p) = ∑' k, f (x k) * p k := by
  unfold atoms
  constructor
  · apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    refine hs.norm.congr fun k => ?_
    rw [norm_mul,Real.norm_of_nonneg (hp k), ENNReal.toReal_ofReal (hp k), mul_comm]
  · rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    exact tsum_congr fun k => by rw [ENNReal.toReal_ofReal (hp k), smul_eq_mul,mul_comm]

lemma atoms_origin (x : Label → ℂ) (p : Label → ℝ)
    (h : ∀ k, x k = 0 → k = 0) :
    atoms x p {0} = ENNReal.ofReal (if x 0 = 0 then p 0 else 0) := by
  rw [atoms,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single 0]
  · by_cases he : x 0 = 0 <;> simp [Measure.smul_apply, Measure.dirac_apply, he]
  · intro k hk
    have he : x k ≠ 0 := fun e => hk (h k e)
    simp [Measure.smul_apply, Measure.dirac_apply, he]

/-- Direct measure. d = 1 gives ν, and d = K gives μ. -/
def directMeasure (U : Fin K → State T) (d : ℝ) : Measure ℂ :=
  atoms (fun k => (Real.sqrt d)⁻¹ • freq T k)
    (fun k => ‖totalAmp U k‖^2 / (K:ℝ)^2)

/-- The ordered pair's contribution to the transformed measure. -/
def pairMeasure (u v : State T) (K : ℕ) (d : ℝ) : Measure ℂ :=
  atoms (fun k => Real.sqrt d • mixedFreq u v k)
    (fun k => d * ‖mixedAmp u v k‖^2 / (K:ℝ)^2)

/-- Transformed measure. d = 1 gives ν′, and d = K gives μ′. -/
def dualMeasure (U : Fin K → State T) (d : ℝ) : Measure ℂ :=
  ∑ i, ∑ j, pairMeasure (U i) (U j) K d

theorem direct_origin (U : Fin K → State T) (hK : 0 < K) {d : ℝ} (hd : 0 < d) :
    directMeasure U d {0} = 1 := by
  rw [directMeasure,atoms_origin]
  · simp [freq,T.ak_zero,totalAmp_zero,div_self (by positivity : (K:ℝ)^2 ≠ 0)]
  · intro k hk
    have hz := (smul_eq_zero.mp hk).resolve_left (by positivity)
    exact ak_inj T (((mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)).trans
      T.ak_zero.symm)

theorem pair_origin (u v : State T) (K : ℕ) {d : ℝ} (hd : 0 < d) :
    pairMeasure u v K d {0} =
      ENNReal.ofReal (if u.phase.χ = v.phase.χ then d * ‖overlap u v‖^2 / (K:ℝ)^2 else 0) := by
  have hz (k : Label) : Real.sqrt d • mixedFreq u v k = 0 ↔ u.phase.χ = v.phase.χ ∧ k = 0 := by
    rw [smul_eq_zero,or_iff_right (Real.sqrt_pos.mpr hd).ne', mixedFreq_zero_iff]
  rw [pairMeasure, atoms_origin _ _ (fun k hk => ((hz k).mp hk).2)]
  simp only [hz, and_true]
  by_cases h : u.phase.χ = v.phase.χ
  · simp only [h,ite_true,mixedAmp_zero u v h]
  · simp [h]

end Vortex
