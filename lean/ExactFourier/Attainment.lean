import ExactFourier.Triangle
import Vortex.Model

/-!
# Triangular states in arbitrary cells

A triangular state is defined by its simple vortex divisor. The characterization
uses arbitrary rotations and arbitrary magnetic boundary phases. Exact transfer
of Fourier coefficients along nested cells gives the same infinite series for
the energy on every compatible cell.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate InnerProductSpace

namespace Vortex
noncomputable section

set_option maxHeartbeats 1200000

variable {T S : Torus}

/-- The prescribed period lattice lies inside a rotated triangular lattice of area one. -/
def Compatible (T : Torus) : Prop :=
  ∃ (r : ℂ) (hr : ‖r‖ = 1), T.Subperiod (triRot r hr)

/-- The zeros are simple and form a translate of a rotated triangular lattice of area one. -/
def Triangular (u : State T) : Prop :=
  ∃ (r : ℂ) (hr : ‖r‖ = 1) (c : ℂ), (triRot r hr).SimpleZeros c u.u.fn

theorem Triangular.compatible {u : State T} (hu : Triangular u) : Compatible T := by
  obtain ⟨r,hr,_,hz⟩ := hu
  exact ⟨r,hr,hz.subperiod u.u.quasi_periodic⟩

/-- Existence on a prescribed cell is equivalent to compatibility, for each phase. -/
theorem triangular_iff_compatible (T : Torus) (p : T.Phase) :
    (∃ (u : Sp p) (hu : ‖u‖ = 1), Triangular (⟨p,u,hu⟩ : State T)) ↔ Compatible T := by
  constructor
  · rintro ⟨u,hu,h⟩
    exact h.compatible
  · rintro ⟨r,hr,h⟩
    obtain ⟨u, _, _, c, hu, _, _, hz⟩ := h.exists_one_flux (triRot_N r hr) p
    exact ⟨u, hu, r, hr, c, hz⟩

theorem triangular_iff_quasiPeriodic (u : State T) :
    Triangular u ↔ ∃ (r : ℂ) (hr : ‖r‖ = 1), T.Subperiod (triRot r hr) ∧
      QuasiPeriodic (triRot r hr).ω u.u.fn := by
  constructor
  · rintro ⟨r,hr,c,hz⟩
    exact ⟨r, hr, hz.subperiod u.u.quasi_periodic,
      hz.one_flux_quasiPeriodic (triRot_N r hr) u.u.isLLL u.u.quasi_periodic⟩
  · rintro ⟨r,hr,_,hq⟩
    obtain ⟨p,v,hv⟩ := Sp.of_fn u.u.isLLL hq
    have hn : v ≠ 0 := by
      intro he
      have hf : u.u.fn = 0 := hv.symm.trans (congrArg Sp.fn he)
      have he' : u.u = 0 := Subtype.ext hf
      have := u.unit
      simp [he'] at this
    obtain ⟨c,hc⟩ := one_flux_simpleZeros (triRot_N r hr) v hn
    exact ⟨r,hr,c,hv ▸ hc⟩

lemma rhoHat_mode (u : State T) (k : Label) :
    rhoHat u k = T.avg (fun z => (density u z : ℂ) * mode (T.ak k) z) := by
  unfold rhoHat mode
  simp only [dot_freq, Complex.ofReal_neg, mul_neg, neg_neg]

lemma density_congr {u : State T} {v : State S} (he : u.u.fn = v.u.fn) :
    density u = density v := by
  unfold density
  rw [he]

lemma density_periodic (u : State T) (j : Label) (z : ℂ) :
    (density u (z - T.lat j) : ℂ) = (density u z : ℂ) := by
  rw [density, density, norm_fn_periodic]

theorem rhoHat_transfer (h : T.Subperiod S) {u : State T} {v : State S}
    (he : u.u.fn = v.u.fn) {k j : Label} (hk : T.ak k = S.ak j) :
    rhoHat u k = rhoHat v j := by
  rw [rhoHat_mode, rhoHat_mode, hk, density_congr he]
  exact h.mode_eq (Complex.continuous_ofReal.comp ((continuous_fn v.u).norm.pow 2))
    (density_periodic v) j

theorem rhoHat_vanish (h : T.Subperiod S) {u : State T} {v : State S}
    (he : u.u.fn = v.u.fn) {k : Label} (hk : ¬ ∃ j, T.ak k = S.ak j) :
    rhoHat u k = 0 := by
  rw [rhoHat_mode, density_congr he]
  exact h.mode_zero (density_periodic v) k hk

theorem q_transfer (h : T.Subperiod S) {u : State T} {v : State S}
    (he : u.u.fn = v.u.fn) {k j : Label} (hk : T.ak k = S.ak j) :
    q u k = q v j := by
  have hs : sk T k = sk S j := by rw [sk, sk, hk]
  apply mul_left_cancel₀ (show G 1 (sk T k) ≠ 0 from (Real.exp_pos _).ne')
  rw [← density_power, rhoHat_transfer h he hk, density_power, hs]

theorem q_vanish (h : T.Subperiod S) {u : State T} {v : State S}
    (he : u.u.fn = v.u.fn) {k : Label} (hk : ¬ ∃ j, T.ak k = S.ak j) :
    q u k = 0 := by
  apply mul_left_cancel₀ (show G 1 (sk T k) ≠ 0 from (Real.exp_pos _).ne')
  rw [← density_power, rhoHat_vanish h he hk, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]

/-- The enlarged cell contributes only zero Fourier coefficients at the additional modes. -/
theorem spectrum_transfer (h : T.Subperiod S) {u : State T} {v : State S}
    (he : u.u.fn = v.u.fn) (P : ℝ → ℝ) : spectrum u P = spectrum v P := by
  choose i hi using h.ak
  have hinj : Function.Injective i := by
    intro j l hjl
    apply ak_inj S
    rw [hi, hi l, hjl]
  have hs : Function.support (fun k => P (sk T k) * q u k) ⊆ Set.range i := by
    intro k hk
    by_contra hki
    have hn : ¬ ∃ j, T.ak k = S.ak j := by
      rintro ⟨j,hj⟩
      exact hki ⟨j,ak_inj T ((hi j).symm.trans hj.symm)⟩
    apply hk
    change P (sk T k) * q u k = 0
    rw [q_vanish h he hn, mul_zero]
  unfold spectrum
  rw [← hinj.tsum_eq hs]
  apply tsum_congr
  intro j
  rw [q_transfer h he (hi j).symm, sk, sk, hi j]

theorem energy_transfer (h : T.Subperiod S) {u : State T} {v : State S}
    (he : u.u.fn = v.u.fn) (a b : ℝ) : energy a b u = energy a b v := by
  rw [energy_eq, energy_eq, spectrum_transfer h he]

/-- All triangular states have the triangular theta sum for every radial profile. -/
theorem triangular_spectrum (u : State T) (hu : Triangular u) (P : ℝ → ℝ) :
    spectrum u P = theta triTorus P := by
  obtain ⟨r,hr,h,hq⟩ := (triangular_iff_quasiPeriodic u).mp hu
  obtain ⟨p,v,hv,he⟩ := h.restrict_unit u.u u.unit hq
  let w : State (triRot r hr) := ⟨p,v,hv⟩
  rw [spectrum_transfer (v := w) h he, spectrum, theta]
  apply tsum_congr
  intro k
  rw [q_one_flux w (triRot_N r hr), mul_one, sk, sk, triRot_ak, norm_mul, hr, one_mul]

theorem triangular_energy (a b : ℝ) (u : State T) (hu : Triangular u) :
    energy a b u = theta triTorus (w a b) := by
  rw [energy_eq, triangular_spectrum u hu]

/-- Every prescribed phase on a compatible cell attains the same triangular value. -/
theorem compatible_attainment (h : Compatible T) (p : T.Phase) :
    ∃ (u : Sp p) (hu : ‖u‖ = 1), Triangular (⟨p,u,hu⟩ : State T) ∧
      ∀ a b, energy a b (⟨p,u,hu⟩ : State T) = theta triTorus (w a b) := by
  obtain ⟨u,hu,ht⟩ := (triangular_iff_compatible T p).mpr h
  exact ⟨u,hu,ht,fun a b => triangular_energy a b _ ht⟩

end
end Vortex
