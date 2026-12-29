import ExactFourier.Grid
import ExactEnergy.Multi

/-! # One orientation and arbitrarily translated components -/

open SQ SQ.Torus
open scoped Real ComplexConjugate InnerProductSpace

namespace Vortex
noncomputable section

variable {T S : Torus} {u v : State T} {d : ℂ}

def Aligned (u : State T) (S : Torus) : Prop :=
  T.Subperiod S ∧ QuasiPeriodic S.ω u.u.fn

def Translated (u v : State T) (d : ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ v.u.fn = c • magTrans d u.u.fn

lemma Translated.refl (u : State T) : Translated u u 0 :=
  ⟨1, norm_one, by rw [magTrans_zero_left, one_smul]⟩

lemma Translated.aligned (h : Translated u v d) (hu : Aligned u S) : Aligned v S := by
  obtain ⟨c,_,he⟩ := h
  refine ⟨hu.1, ?_⟩
  rw [he]
  intro k
  obtain ⟨b,hb,he⟩ := quasiPeriodic_magTrans hu.2 d k
  refine ⟨b,hb,fun z => ?_⟩
  rw [magTrans_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, he]
  ring

lemma Translated.density_eq (h : Translated u v d) (z : ℂ) :
    density v z = density u (z - d) := by
  obtain ⟨c,hc,he⟩ := h
  rw [density, density, he, Pi.smul_apply, norm_smul, hc, one_mul, norm_magTrans]

theorem Translated.A_eq (h : Translated u v d) (k : Label) :
    A v.u k = mode (T.ak k) d * A u.u k := by
  have he : rhoHat v k = mode (T.ak k) d * rhoHat u k := by
    rw [rhoHat_mode, rhoHat_mode, ← avg_const_mul]
    have hp : ∀ j z, (density v (z - T.lat j) : ℂ) * mode (T.ak k) (z - T.lat j) =
        (density v z : ℂ) * mode (T.ak k) z := by
      intro j z
      rw [density_periodic, mode_sub, mode_lat, div_one]
    rw [← avg_translate (T := T) (F := fun z => (density v z : ℂ) * mode (T.ak k) z) hp d]
    apply congrArg T.avg
    funext z
    rw [h.density_eq, add_sub_cancel_right, mode_add]
    ring
  rw [density_fourier, density_fourier, mul_left_comm (mode _ d)] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') he

theorem exists_translated (u : State T) (d : ℂ) : ∃ v, Translated u v d := by
  obtain ⟨p,v,hv⟩ := Sp.of_fn (isLLL_magTrans d u.u.isLLL) (quasiPeriodic_magTrans u.u.quasi_periodic d)
  have hn : ‖v‖ = 1 := by
    have he : ⟪v,v⟫_ℂ = ⟪u.u,u.u⟫_ℂ := by
      rw [Sp.inner_def, hv, inner_translate]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, u.unit] at he
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by exact_mod_cast he)
  exact ⟨State.mk p v hn,1,norm_one,by rw [one_smul]; exact hv⟩

theorem Aligned.exists_translated (hu : Aligned u S) (hv : Aligned v S) (hS : S.N = 1) :
    ∃ d, Translated u v d := by
  obtain ⟨p,x,hx,ex⟩ := hu.1.restrict_unit u.u u.unit hu.2
  obtain ⟨q,y,hy,ey⟩ := hv.1.restrict_unit v.u v.unit hv.2
  obtain ⟨d,c,hc,he⟩ := one_flux_translate hS x y hx hy
  exact ⟨d,c,hc,by rw [ex,ey,he]⟩

theorem Aligned.q_one (h : Aligned u S) (hS : S.N = 1) {k j : Label}
    (hk : T.ak k = S.lat j) : q u k = 1 := by
  obtain ⟨p,x,hx,ex⟩ := h.1.restrict_unit u.u u.unit h.2
  let w := State.mk p x hx
  rw [q_transfer (v := w) h.1 ex (show T.ak k = S.ak j by rw [hk, ak, hS, Nat.cast_one, div_one])]
  exact q_one_flux w hS j

theorem Aligned.A_ne_zero (h : Aligned u S) (hS : S.N = 1) {k j : Label}
    (hk : T.ak k = S.lat j) : A u.u k ≠ 0 := by
  intro he
  have hh := h.q_one hS hk
  simp [q,he] at hh

theorem Aligned.support (h : Aligned u S) (hS : S.N = 1) {k : Label}
    (hk : A u.u k ≠ 0) : ∃ j, T.ak k = S.lat j := by
  obtain ⟨p,x,hx,ex⟩ := h.1.restrict_unit u.u u.unit h.2
  by_contra hn
  have he := q_vanish (v := State.mk p x hx) h.1 ex (k := k)
    (by simpa only [ak, hS, Nat.cast_one, div_one] using hn)
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)) he

variable {r : ℂ} {hr : ‖r‖ = 1}

lemma Aligned.triangular (h : Aligned u (triRot r hr)) : Triangular u :=
  (triangular_iff_quasiPeriodic _).mpr ⟨r,hr,h⟩

lemma Triangular.aligned {u : State T} (hu : Triangular u) : ∃ r hr, Aligned u (triRot r hr) :=
  (triangular_iff_quasiPeriodic _).mp hu

end
end Vortex
