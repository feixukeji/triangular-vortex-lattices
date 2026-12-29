import ExactFourier.Aligned

/-! # Interlaced triangular states and their multicomponent energy -/

open SQ SQ.Torus
open scoped Real ComplexConjugate Classical

namespace Vortex
noncomputable section

set_option maxHeartbeats 550000

variable {K : ℕ} {T : Torus} {U : Fin K → State T}

/-- Arbitrarily ordered and phased magnetic translates by the cosets of
Γ / conj η modulo Γ, with Γ a unit-area triangular lattice. -/
def Interlaced (U : Fin K → State T) : Prop :=
  ∃ (r : ℂ) (hr : ‖r‖ = 1) (a : Label) (d : Fin K → ℂ) (u : State T),
    Aligned u (triRot r hr) ∧ InterlaceGrid (triRot r hr) a d ∧
      ∀ i, Translated u (U i) (d i)

/-- The necessary integer part of the total-density shell condition. -/
def TotalShells (U : Fin K → State T) : Prop :=
  ∀ k, totalAmp U k ≠ 0 → ∃ n : ℤ, triBeta * sk T k = (K : ℝ) * (n : ℝ)

lemma Interlaced.triangular (h : Interlaced U) (i : Fin K) : Triangular (U i) := by
  obtain ⟨_,_,_,_,_,hu,_,ht⟩ := h
  exact ((ht i).aligned hu).triangular

theorem Aligned.exists_interlaced {r : ℂ} {hr : ‖r‖ = 1} {u : State T}
    (hu : Aligned u (triRot r hr)) (hK : 0 < K) (hn : EisensteinNorm K) :
    ∃ U : Fin K → State T, Interlaced U := by
  obtain ⟨a,ha⟩ := hn.exists_label
  obtain ⟨d,hd⟩ := exists_interlaceGrid r hr hK ha
  choose U hU using fun i => Vortex.exists_translated u (d i)
  exact ⟨U,r,hr,a,d,u,hu,hd,hU⟩

theorem exists_interlaced (hK : 0 < K) (hn : EisensteinNorm K) :
    ∃ (T : Torus) (U : Fin K → State T), Interlaced U := by
  let S := triRot 1 norm_one
  obtain ⟨p,_⟩ := exists_phase S.isLLL_thetaWave (thetaWave_quasiPeriodic (T := S) rfl)
  obtain ⟨v,hv⟩ := exists_unit_sp (T := S) rfl p
  have hu : Aligned (State.mk p v hv) S := ⟨Subperiod.refl S,v.quasi_periodic⟩
  exact ⟨S,hu.exists_interlaced hK hn⟩

/-- Exactly the finer reciprocal lattice survives. No convergence premise is
needed since this is an identity for individual Fourier coefficients. -/
theorem Interlaced.modes (h : Interlaced U) :
    ∃ (r : ℂ) (hr : ‖r‖ = 1) (a : Label),
      eisNorm a = K ∧ eis a ≠ 0 ∧ T.Subperiod (triRot r hr) ∧
      ∀ k, ‖totalAmp U k‖ ^ 2 =
        if ∃ j, T.ak k = eis a * (triRot r hr).lat j then (K : ℝ)^2 else 0 := by
  obtain ⟨r,hr,a,d,u,hu,hg,ht⟩ := h
  refine ⟨r,hr,a,hg.index,eis_ne_zero hg.pos hg.index,hu.1,fun k => ?_⟩
  have he : totalAmp U k = (∑ i, mode (T.ak k) (d i)) * A u.u k := by
    rw [totalAmp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (ht i).A_eq k
  rw [he]
  by_cases hin : ∃ j, T.ak k = (triRot r hr).lat j
  · rw [hg.sum_mode hin]
    obtain ⟨j,hj⟩ := hin
    have hq := hu.q_one (triRot_N r hr) hj
    unfold q at hq
    split <;> simp [mul_pow, hq]
  · have hn : A u.u k = 0 := by_contra fun hne => hin (hu.support (triRot_N r hr) hne)
    have hout : ¬ ∃ j, T.ak k = eis a * (triRot r hr).lat j := by
      rintro ⟨j,hj⟩
      exact hin ⟨eisMul a j, hj.trans (triRot_lat_mul r hr a j).symm⟩
    simp [hn,hout]

lemma fine_scale {r : ℂ} {hr : ‖r‖ = 1} {a : Label} (ha : eisNorm a = K)
    {j k : Label} (hk : T.ak k = eis a * (triRot r hr).lat j) :
    sk T k = K * sk triTorus j := by
  rw [sk, hk, triRot_lat, norm_mul, norm_mul, hr, one_mul, mul_pow, norm_eis_sq, ha,
    sk, ak, triTorus_N, Nat.cast_one, div_one]
  push_cast
  rfl

theorem Interlaced.totalShells (h : Interlaced U) : TotalShells U := by
  obtain ⟨r,hr,a,ha,_,_,hm⟩ := h.modes
  intro k hk
  have hin : ∃ j, T.ak k = eis a * (triRot r hr).lat j := by
    by_contra hout
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hk) ((hm k).trans (ite_eq_right hout))
  obtain ⟨j,hj⟩ := hin
  refine ⟨eisNorm j, ?_⟩
  rw [fine_scale ha hj, mul_left_comm, sk, ak, triTorus_N, Nat.cast_one, div_one,
    norm_tri_lat_sq, mul_div_cancel₀ _ triBeta_pos.ne', eisNorm]
  push_cast
  rfl

theorem Interlaced.total_spectrum (h : Interlaced U) (P : ℝ → ℝ) :
    (∑' k, P (sk T k) * ‖totalAmp U k‖ ^ 2) =
      (K:ℝ)^2 * theta triTorus (fun x => P (K*x)) := by
  obtain ⟨r,hr,a,ha,hn,hs,hm⟩ := h.modes
  have hex (j : Label) : ∃ k, T.ak k = eis a * (triRot r hr).lat j := by
    obtain ⟨k,hk⟩ := hs.ak (eisMul a j)
    rw [ak, triRot_N, Nat.cast_one, div_one, triRot_lat_mul] at hk
    exact ⟨k,hk.symm⟩
  choose ι hι using hex
  have hi : Function.Injective ι := by
    intro i j he
    apply triRot_lat_injective r hr
    apply mul_left_cancel₀ hn
    rw [← hι, ← hι, he]
  have hsupp : Function.support (fun k => P (sk T k) * ‖totalAmp U k‖ ^ 2) ⊆ Set.range ι := by
    intro k hk
    by_contra hout
    have hv : ¬ ∃ j, T.ak k = eis a * (triRot r hr).lat j := by
      rintro ⟨j,hj⟩
      exact hout ⟨j,ak_inj T ((hι j).trans hj.symm)⟩
    apply hk
    dsimp only
    rw [hm, ite_eq_right hv, mul_zero]
  rw [← hi.tsum_eq hsupp, theta, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [hm, ite_eq_left ⟨j,hι j⟩, fine_scale ha (hι j), mul_comm]

theorem interlaced_energy {a : ℝ} (ha : 0 ≤ a) (b α : ℝ) (U : Fin K → State T)
    (h : Interlaced U) : multiEnergy a b α U =
      (1 - α) * K * theta triTorus (w a b) +
        α * (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x)) := by
  have he : multiEnergy a b 1 U = (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x)) := by
    simpa [multiEnergy,multiPower] using h.total_spectrum (w a b)
  rw [multiEnergy_affine U ha, he]
  simp only [fun i => triangular_energy a b (U i) (h.triangular i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end
end Vortex
