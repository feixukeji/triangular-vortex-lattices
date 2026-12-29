import ExactFourier.Attainment
import ExactFourier.Lines

/-!
# Descending to a proper magnetic period cell

An overlap of modulus one gives a genuine additional magnetic translation.
Completing the primitive direction to a unimodular basis and replacing its
first vector by a fraction of itself divides the flux by the chosen prime.
This keeps the function and all of its nonzero spectral data unchanged.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate InnerProductSpace

namespace Vortex
noncomputable section

set_option maxHeartbeats 800000

variable {T S : Torus}

/-- Equality in the overlap bound is equivalent to magnetic periodicity. -/
theorem q_eq_one_iff (u : State T) (k : Label) :
    q u k = 1 ↔ T.ak k ∈ magneticPeriods u.u.fn := by
  constructor
  · intro h
    have hn : ‖A u.u k‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (show ‖A u.u k‖ ^ 2 = (1 : ℝ) ^ 2 by rw [one_pow]; exact h)
    have he : A u.u k • u.u = (rep u.phase).U k u.u := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hn, u.unit, (rep u.phase).norm_U, u.unit,
        inner_smul_left, ← A_def, Complex.conj_mul', hn]
      norm_num
    exact ⟨A u.u k, hn, congrArg Sp.fn he.symm⟩
  · rintro ⟨c,hc,he⟩
    have hv : (rep u.phase).U k u.u = c • u.u := Subtype.ext he
    rw [q, A_def, hv, inner_smul_right, inner_self_eq_norm_sq_to_K, u.unit]
    simp [hc]

private lemma Direction.companion {x : Label} (hx : Direction x) : ∃ y, det2 x y = 1 := by
  rcases hx with h | h
  · exact ⟨![0,1], by simp [det2, h]⟩
  · exact ⟨![-1,0], by simp [det2, h]⟩

private lemma unimodular_expansion {x y : Label} (h : det2 x y = 1) (k : Label) :
    k = det2 k y • x + det2 x k • y := by
  unfold det2 at h
  funext i
  fin_cases i
  · change k 0 = det2 k y * x 0 + det2 x k * y 0
    unfold det2
    linear_combination -(k 0) * h
  · change k 1 = det2 k y * x 1 + det2 x k * y 1
    unfold det2
    linear_combination -(k 1) * h

private lemma torus_of_generators (a b : ℂ) {M : ℕ} (hM : 0 < M) (ha : crs a b = M) :
    ∃ S : Torus, S.N = M ∧ S.ω 0 = a ∧ S.ω 1 = b := by
  have hn : crs a b ≠ 0 := by rw [ha]; exact_mod_cast hM.ne'
  let ω := basisOfLinearIndependentOfCardEqFinrank (independent_of_area hn)
    (Module.finrank_eq_card_basis Complex.basisOneI).symm
  have hw : (ω : Fin 2 → ℂ) = ![a,b] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  exact ⟨⟨ω, M, hM, by rw [hw]; exact ha⟩, rfl, congrFun hw 0, congrFun hw 1⟩

private theorem smaller_cell {p M : ℕ} (hN : T.N = p * M)
    {x : Label} (hx : Direction x) {u : State T} (hq : q u ((M : ℤ) • x) = 1) :
    ∃ S : Torus, S.N = M ∧ T.Subperiod S ∧ QuasiPeriodic S.ω u.u.fn := by
  obtain ⟨y,hy⟩ := hx.companion
  have hM : 0 < M := by
    have hh := T.N_pos
    rw [hN] at hh
    exact Nat.pos_of_mul_pos_left hh
  let a := T.ak ((M : ℤ) • x)
  let b := T.lat y
  have ha : crs a b = M := by
    unfold a b
    rw [crs_antisymm, crs_lat_ak,
      show det2 y ((M : ℤ) • x) = -(M : ℤ) * det2 x y by simp [det2]; ring, hy]
    push_cast
    ring
  have hscale : (p : ℂ) * a = T.lat x := by
    unfold a
    rw [← T.ak_smul_N x, ak, ak, lat_zsmul, lat_zsmul, hN]
    push_cast
    ring
  obtain ⟨S,hS,h₀,h₁⟩ := torus_of_generators a b hM ha
  refine ⟨S, hS, ?_, quasiPeriodic_of_generators ?_ ?_⟩
  · intro k
    refine ⟨![det2 k y * p, det2 x k], ?_⟩
    calc
      T.lat k = T.lat (det2 k y • x + det2 x k • y) :=
        congrArg T.lat (unimodular_expansion hy k)
      _ = _ := by
        rw [lat_add, lat_zsmul, lat_zsmul, ← hscale]
        change _ = clat S.ω ![det2 k y * p, det2 x k]
        rw [clat, h₀, h₁]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        change _ = ((det2 k y * (p : ℤ) : ℤ) : ℂ) * a + (det2 x k : ℂ) * T.lat y
        push_cast
        ring
  · rw [h₀]
    exact (q_eq_one_iff u _).mp hq
  · rw [h₁]
    obtain ⟨c,hc,he⟩ := u.u.quasi_periodic y
    exact ⟨c,hc,funext he⟩

lemma IntegralShells.transfer {u : State T} (hu : IntegralShells u)
    (h : T.Subperiod S) {v : State S} (he : u.u.fn = v.u.fn) : IntegralShells v := by
  intro j hj
  obtain ⟨k,hk⟩ := h.ak j
  have hq := q_transfer h he hk.symm
  obtain ⟨n,hn⟩ := hu k (hj.trans_eq hq.symm)
  exact ⟨n, by rw [sk, hk]; exact hn⟩

/-- A state supported on integer shells at composite or prime flux descends
through every prime divisor of its flux. -/
theorem IntegralShells.descend {u : State T} (h : IntegralShells u)
    {p M : ℕ} (hp : p.Prime) (hN : T.N = p * M) :
    ∃ (S : Torus) (v : State S), S.N = M ∧ T.Subperiod S ∧
      u.u.fn = v.u.fn ∧ IntegralShells v := by
  obtain ⟨x,hx,hq⟩ := h.saturated_direction hp hN
  obtain ⟨S,hS,hsub,hper⟩ := smaller_cell hN hx hq
  obtain ⟨q,v,hv,he⟩ := hsub.restrict_unit u.u u.unit hper
  exact ⟨S, ⟨q,v,hv⟩, hS, hsub, he, h.transfer hsub he⟩

end
end Vortex
