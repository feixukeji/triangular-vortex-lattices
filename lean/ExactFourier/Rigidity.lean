import ExactFourier.Descent
import Vortex.UnitRigidity

/-!
# Rigidity of the integer-shell condition at every flux

This proof descends on the flux. It uses the rank-one projector on the
original cell and the arithmetic of two supported modes, avoiding any need
to classify ideals or choose a decomposition of the representation.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate Classical

namespace Vortex
noncomputable section

set_option maxHeartbeats 650000

variable {T : Torus}

private theorem shell_descent (n : ℕ) :
    ∀ {S : Torus} (v : State S), S.N = n → IntegralShells v → Triangular v := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S v hS h
    by_cases he : S.N = 1
    · apply triangular_of_unit_integral v he
      intro k
      obtain ⟨a,ha⟩ := h _ (show 0 < q v ((S.N : ℤ) • k) by rw [q_central]; exact one_pos)
      rw [sk, ak_smul_N] at ha
      exact ⟨a, ha⟩
    obtain ⟨p,hp,M,hM⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨R,w,hR,_,hw,hi⟩ := h.descend hp hM
    have hlt : M < n := by
      rw [← hS, hM]
      have hm : 0 < M := hR ▸ R.N_pos
      exact lt_mul_of_one_lt_left hm hp.one_lt
    obtain ⟨r,hr,c,hc⟩ := ih M hlt w hR hi
    exact ⟨r,hr,c,by rw [hw]; exact hc⟩

/-- If each nonzero overlap lies on an integer shell, the zeros are exactly
a translated, rotated triangular array of simple zeros. -/
theorem triangular_of_shells (u : State T)
    (h : ∀ k, 0 < q u k → ∃ n : ℤ, triBeta * sk T k = (n : ℝ)) :
    Triangular u :=
  shell_descent T.N u rfl h

/-- Full recovery of the overlaps, including all zero modes of a larger cell. -/
theorem Triangular.modes {u : State T} (hu : Triangular u) :
    ∃ (r : ℂ) (hr : ‖r‖ = 1), T.Subperiod (triRot r hr) ∧
      ∀ k, q u k = if ∃ j, T.ak k = r * triTorus.lat j then 1 else 0 := by
  obtain ⟨r,hr,h,hq⟩ := (triangular_iff_quasiPeriodic u).mp hu
  obtain ⟨p,v,hv,he⟩ := h.restrict_unit u.u u.unit hq
  let w : State (triRot r hr) := ⟨p,v,hv⟩
  have ha (j : Label) : (triRot r hr).ak j = r * triTorus.lat j := by
    rw [triRot_ak, ak, triTorus_N, Nat.cast_one, div_one]
  refine ⟨r,hr,h,fun k => ?_⟩
  split
  · rename_i hk
    obtain ⟨j,hj⟩ := hk
    rw [q_transfer (v := w) h he (hj.trans (ha j).symm)]
    exact q_one_flux w (triRot_N r hr) j
  · rename_i hk
    apply q_vanish (v := w) h he
    rintro ⟨j,hj⟩
    exact hk ⟨j,hj.trans (ha j)⟩

theorem Triangular.integralShells {u : State T} (hu : Triangular u) : IntegralShells u := by
  obtain ⟨r,hr,_,hm⟩ := hu.modes
  intro k hk
  have he : ∃ j, T.ak k = r * triTorus.lat j := by
    by_contra hn
    simp [hm k, hn] at hk
  obtain ⟨j,hj⟩ := he
  refine ⟨j 0 ^ 2 + j 0 * j 1 + j 1 ^ 2, ?_⟩
  rw [sk, hj, norm_mul, hr, one_mul, norm_tri_lat_sq, mul_div_cancel₀ _ triBeta_pos.ne']
  push_cast
  rfl

/-- The integer shell constraint is equivalent to the geometric definition
of triangularity, at arbitrary integer flux and for arbitrary phases. -/
theorem triangular_iff_shells (u : State T) :
    Triangular u ↔ ∀ k, 0 < q u k → ∃ n : ℤ, triBeta * sk T k = (n : ℝ) :=
  ⟨fun hu => hu.integralShells, triangular_of_shells u⟩

/-- Another equivalent criterion is saturation on every site of some rotated
unit triangular lattice. No hypothesis on the other modes is needed. -/
theorem triangular_iff_saturated (u : State T) :
    Triangular u ↔ ∃ r : ℂ, ‖r‖ = 1 ∧
      ∀ j, ∃ k, T.ak k = r * triTorus.lat j ∧ q u k = 1 := by
  constructor
  · intro hu
    obtain ⟨r,hr,h,hm⟩ := hu.modes
    refine ⟨r,hr,fun j => ?_⟩
    obtain ⟨k,hk⟩ := h.ak j
    rw [triRot_ak, ak, triTorus_N, Nat.cast_one, div_one] at hk
    have he : ∃ i, T.ak k = r * triTorus.lat i := ⟨j,hk.symm⟩
    exact ⟨k,hk.symm,by simp [hm k,he]⟩
  · rintro ⟨r,hr,h⟩
    have hq : QuasiPeriodic (triRot r hr).ω u.u.fn := by
      intro j
      obtain ⟨k,hk,hq⟩ := h j
      obtain ⟨c,hc,he⟩ := (q_eq_one_iff u k).mp hq
      rw [hk, ← triRot_lat r hr] at he
      exact ⟨c,hc,congrFun he⟩
    obtain ⟨p,v,hv⟩ := Sp.of_fn u.u.isLLL hq
    have hn : v ≠ 0 := by
      intro he
      have hf : u.u.fn = 0 := hv.symm.trans (congrArg Sp.fn he)
      have he' : u.u = 0 := Subtype.ext hf
      have := u.unit
      simp [he'] at this
    obtain ⟨c,hc⟩ := one_flux_simpleZeros (triRot_N r hr) v hn
    exact ⟨r,hr,c,hv ▸ hc⟩

end
end Vortex
