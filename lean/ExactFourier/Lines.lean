import ExactFourier.Projection
import ExactFourier.Shells

/-! # A saturated displacement along a primitive line modulo each prime divisor -/

open SQ SQ.Torus
open scoped Real ComplexConjugate InnerProductSpace

namespace Vortex
noncomputable section

set_option maxHeartbeats 600000

variable {T : Torus} {p : ℕ}

/-- A line representative which is already a primitive integer vector. -/
def Direction (x : Label) : Prop := x 0 = 1 ∨ x 1 = 1

private lemma normalized_line (hp : p.Prime) {k : Label}
    (hk : ¬ (p : ℤ) ∣ k 0 ∨ ¬ (p : ℤ) ∣ k 1) :
    ∃ x, Direction x ∧ ∀ m, (p : ℤ) ∣ det2 m k → (p : ℤ) ∣ det2 m x := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  rcases hk with h | h
  · obtain ⟨a,b,hab⟩ := hpr.coprime_iff_not_dvd.mpr h
    refine ⟨![1, b * k 1], Or.inl rfl, fun m hm => ?_⟩
    obtain ⟨r,hr⟩ := hm
    refine ⟨b * r - a * m 1, ?_⟩
    simp [det2] at hr ⊢
    linear_combination b * hr + m 1 * hab
  · obtain ⟨a,b,hab⟩ := hpr.coprime_iff_not_dvd.mpr h
    refine ⟨![b * k 0, 1], Or.inr rfl, fun m hm => ?_⟩
    obtain ⟨r,hr⟩ := hm
    refine ⟨b * r + a * m 0, ?_⟩
    simp [det2] at hr ⊢
    linear_combination b * hr - m 0 * hab

private lemma primitive_of_det {k l : Label} (h : ¬ (p : ℤ) ∣ det2 k l) :
    ¬ (p : ℤ) ∣ k 0 ∨ ¬ (p : ℤ) ∣ k 1 := by
  by_contra! hs
  exact h (dvd_sub (dvd_mul_of_dvd_left hs.1 _) (dvd_mul_of_dvd_left hs.2 _))

private theorem IntegralShells.directions {u : State T} (h : IntegralShells u)
    (hp : p.Prime) (hN : p ∣ T.N) :
    ∃ x y, Direction x ∧ Direction y ∧ (x = y ∨ ¬ (p : ℤ) ∣ 2) ∧
      ∀ m, 0 < q u m → (p : ℤ) ∣ det2 m x ∨ (p : ℤ) ∣ det2 m y := by
  by_cases hi : ∃ k l, 0 < q u k ∧ 0 < q u l ∧ ¬ (p : ℤ) ∣ det2 k l
  · obtain ⟨k,l,hk,hl,he⟩ := hi
    obtain ⟨hp2,ht⟩ := h.two_lines hp hN hk hl he
    have he' : ¬ (p : ℤ) ∣ det2 l k := by
      rw [show det2 l k = -det2 k l by unfold det2; ring, dvd_neg]
      exact he
    obtain ⟨x,hx,hx'⟩ := normalized_line hp (primitive_of_det he)
    obtain ⟨y,hy,hy'⟩ := normalized_line hp (primitive_of_det he')
    exact ⟨x,y,hx,hy,Or.inr hp2,fun m hm => (ht _ hm).imp (hx' _) (hy' _)⟩
  by_cases hk : ∃ k, 0 < q u k ∧ (¬ (p : ℤ) ∣ k 0 ∨ ¬ (p : ℤ) ∣ k 1)
  · obtain ⟨k,hk,hk'⟩ := hk
    obtain ⟨x,hx,hx'⟩ := normalized_line hp hk'
    exact ⟨x,x,hx,hx,Or.inl rfl, fun m hm =>
      Or.inl (hx' _ (by by_contra he; exact hi ⟨m,k,hm,hk,he⟩))⟩
  refine ⟨![1,0],![1,0],Or.inl rfl,Or.inl rfl,Or.inl rfl,fun m hm => Or.inl ?_⟩
  by_contra he
  exact hk ⟨m,hm,primitive_of_det he⟩

private lemma divides_scaled {x m : Label} {M : ℕ} (hN : T.N = p * M)
    (h : (p : ℤ) ∣ det2 m x) : (T.N : ℤ) ∣ det2 m ((M : ℤ) • x) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a, ?_⟩
  rw [hN]
  simp [det2] at ha ⊢
  linear_combination (M : ℤ) * ha

private lemma odd_commutator {x y : Label} {M : ℕ} (hN : T.N = p * M)
    (hp : p.Prime) (h : x = y ∨ ¬ (p : ℤ) ∣ 2) :
    (T.N : ℤ) ∣ 2 * det2 ((M : ℤ) • y) ((M : ℤ) • x) →
      (T.N : ℤ) ∣ det2 ((M : ℤ) • y) ((M : ℤ) • x) := by
  intro he
  rcases h with rfl | hp2
  · simp [det2, mul_comm]
  apply divides_scaled hN
  have hM : (M : ℤ) ≠ 0 := by
    have := T.N_pos
    intro h0
    have hh : M = 0 := by exact_mod_cast h0
    simp [hN, hh] at this
  apply ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hp2).dvd_of_dvd_mul_left
  obtain ⟨a,ha⟩ := he
  refine ⟨a, mul_left_cancel₀ hM ?_⟩
  rw [hN] at ha
  simp only [det2, Pi.smul_apply, smul_eq_mul, Nat.cast_mul] at ha ⊢
  linear_combination ha

/-- Removing a prime factor from the flux is possible with a saturated Weyl mode. -/
theorem IntegralShells.saturated_direction {u : State T} (h : IntegralShells u)
    {M : ℕ} (hp : p.Prime) (hN : T.N = p * M) :
    ∃ x, Direction x ∧ q u ((M : ℤ) • x) = 1 := by
  obtain ⟨x,y,hx,hy,ho,hxy⟩ := h.directions hp ⟨M,hN⟩
  have hq : q u ((M : ℤ) • x) = 1 ∨ q u ((M : ℤ) • y) = 1 :=
    (rep u.phase).two_kernels T.N_pos Sp.finrank_le u.unit (odd_commutator hN hp ho)
      (fun k hk => (hxy k hk).imp (divides_scaled hN) (divides_scaled hN))
  exact hq.elim (fun e => ⟨x,hx,e⟩) (fun e => ⟨y,hy,e⟩)

end
end Vortex
