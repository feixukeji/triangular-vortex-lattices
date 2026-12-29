import SQ.A.Pairing
import ExactIntegration.Kernel

/-!
# The normalized lowest Landau level and its reciprocal lattice

We index frequencies by k ∈ ℤ². With the positively oriented basis of T, the
frequency is ξ = -i λ(k)/N. Thus T.ak k = Jξ, and the phase in the Toeplitz
identity is precisely the negative Fourier phase. All sums in this file run
over the entire lattice.
-/
noncomputable section
open SQ SQ.Torus MeasureTheory
open scoped Real ComplexConjugate InnerProductSpace FourierTransform
namespace Vortex

set_option maxHeartbeats 350000

abbrev Label := Fin 2 → ℤ

/-- Boundary data and a unit vector in the space of magnetic-periodic
entire fields times the LLL Gaussian. Its norm uses the cell average. -/
def State (T : Torus) := Σ p : T.Phase, {x : Sp p // ‖x‖ = 1}

variable {T : Torus}

def State.mk (p : T.Phase) (x : Sp p) (hx : ‖x‖ = 1) : State T := ⟨p,x,hx⟩

def State.phase (u : State T) := u.1

def State.u (u : State T) : Sp u.phase := u.2.1

theorem State.unit (u : State T) : ‖u.u‖ = 1 := u.2.2

theorem State.mass_one (u : State T) : ms u.u = 1 := by
  rw [← norm_sq_eq_mass, u.unit, one_pow]

theorem State.admissible (u : State T) :
    IsLLL u.u.fn ∧ QuasiPeriodic T.ω u.u.fn ∧ mass T.ω u.u.fn = 1 := by
  have h := (u.u : T.V u.phase.χ).property
  refine ⟨h.1, fun k => ⟨u.phase.χ k, u.phase.norm k, fun z => ?_⟩, u.mass_one⟩
  exact congrFun (h.2 k) z

/-- No additional restrictions on the field are imposed by using a phase space. -/
theorem state_iff (T : Torus) (f : ℂ → ℂ) :
    (∃ u : State T, u.u.fn = f) ↔
      IsLLL f ∧ QuasiPeriodic T.ω f ∧ mass T.ω f = 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact u.admissible
  · rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨p,hp⟩ := exists_phase (T := T) h₁ h₂
    let x : Sp p := Sp.mk f hp
    have he : ‖x‖ ^ 2 = 1 := (norm_sq_eq_mass x).trans h₃
    have hn := norm_nonneg x
    exact ⟨⟨p,⟨x,by nlinarith⟩⟩, rfl⟩

def freq (T : Torus) (k : Label) : ℂ := -Complex.I * T.ak k

def dot (x y : ℂ) : ℝ := (conj x * y).re

lemma dot_freq (k : Label) (z : ℂ) : dot (freq T k) z = -crs (T.ak k) z := by
  simp [dot, freq, crs, mul_assoc]

lemma J_freq (T : Torus) (k : Label) : Complex.I * freq T k = T.ak k := by
  rw [freq, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

lemma freq_norm (T : Torus) (k : Label) : ‖freq T k‖ = ‖T.ak k‖ := by
  simp [freq]

lemma dot_period (T : Torus) (k m : Label) : dot (freq T k) (T.lat m) = det2 m k := by
  rw [dot_freq, crs_antisymm, T.crs_lat_ak, neg_neg]

theorem ak_inj (T : Torus) : Function.Injective T.ak := by
  intro i j e
  have h (m : Label) : det2 m i = det2 m j := by
    have eq := T.crs_lat_ak m i
    rw [e, T.crs_lat_ak] at eq
    exact_mod_cast eq.symm
  have h₀ := h ![0,1]
  have h₁ := h ![1,0]
  simp [det2] at h₀ h₁
  funext k
  fin_cases k <;> assumption

theorem sk_pos (T : Torus) {k : Label} (hk : k ≠ 0) : 0 < sk T k := by
  have hv : T.ak k ≠ 0 := fun e => hk (ak_inj T (e.trans T.ak_zero.symm))
  exact pow_pos (norm_pos_iff.mpr hv) 2

def density (u : State T) (z : ℂ) : ℝ := ‖u.u.fn z‖ ^ 2

def rhoHat (u : State T) (k : Label) : ℂ :=
  T.avg fun z => (density u z : ℂ) * Complex.exp (-(2 * π * Complex.I * dot (freq T k) z))

def q (u : State T) (k : Label) : ℝ := ‖A u.u k‖ ^ 2

def G (σ x : ℝ) := Real.exp (-(π * σ * x))

def w (a b x : ℝ) := (1 - b * F a (Real.sqrt x)) * G 1 x

def spectrum (u : State T) (P : ℝ → ℝ) := ∑' k : Label, P (sk T k) * q u k

def theta (T : Torus) (P : ℝ → ℝ) := ∑' k : Label, P (sk T k)

def energy (a b : ℝ) (u : State T) :=
  ∑' k : Label, (1 - b * F a ‖freq T k‖) * ‖rhoHat u k‖ ^ 2

theorem density_fourier (u : State T) (k : Label) :
    rhoHat u k = (Real.exp (-(π * sk T k) / 2) : ℂ) * A u.u k := by
  rw [rhoHat, A_def, sk, ← toeplitz]
  apply congrArg T.avg
  funext z
  rw [density, dot_freq, Complex.ofReal_neg, mul_neg, neg_neg, mul_comm (conj _), Complex.mul_conj']
  push_cast
  rfl

lemma q_bounds (u : State T) (k : Label) : 0 ≤ q u k ∧ q u k ≤ 1 := by
  have h := norm_A_le u.u k
  rw [u.mass_one] at h
  exact ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) h⟩

@[simp] lemma q_zero (u : State T) : q u 0 = 1 := by
  simp [q, A_zero, u.mass_one]

theorem q_period (u : State T) (k m : Label) :
    q u (k + (T.N : ℤ) • m) = q u k := by
  rw [q, q, A_shift, norm_mul, norm_mul, norm_inv, norm_ph, u.phase.norm]
  simp

theorem q_central (u : State T) (m : Label) :
    q u ((T.N : ℤ) • m) = 1 := by simpa using q_period u 0 m

theorem q_one_flux (u : State T) (h : T.N = 1) (k : Label) : q u k = 1 := by
  simpa [h] using q_central u k

theorem density_power (u : State T) (k : Label) :
    ‖rhoHat u k‖ ^ 2 = G 1 (sk T k) * q u k := by
  rw [density_fourier, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, sq, ← Real.exp_add]
  unfold G q
  congr 2
  ring

theorem energy_eq (a b : ℝ) (u : State T) : energy a b u = spectrum u (w a b) := by
  unfold energy spectrum
  apply tsum_congr
  intro k
  rw [density_power, freq_norm, w, sk, Real.sqrt_sq (norm_nonneg _), mul_assoc]

theorem energy_one_flux (a b : ℝ) (u : State T) (h : T.N = 1) :
    energy a b u = theta T (w a b) := by
  rw [energy_eq]
  simp [spectrum, theta, q_one_flux u h]

theorem contact_parseval (u : State T) :
    spectrum u (G 1) = cellAvg T.ω (fun z => density u z * density u z) := by
  apply Complex.ofReal_injective
  unfold density
  rw [spectrum, Complex.ofReal_tsum, ← (parseval u.u u.u).tsum_eq]
  apply tsum_congr
  intro k
  rw [G, mul_one, Complex.ofReal_mul, q, Complex.mul_conj']
  push_cast
  rfl

end Vortex
