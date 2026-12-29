import ExactFourier.Interlaced

/-!
# The first three shells determine the orientation

The shells of norm 1, 3 and 4 in a triangular lattice are each a single
orbit. One supported mode on such a shell of a triangular lattice determines
the component's entire period lattice up to the choice of basis.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate Classical

namespace Vortex
noncomputable section

set_option maxHeartbeats 650000

def ShortShell (n : ℤ) := n = 1 ∨ n = 3 ∨ n = 4

private lemma short_coords (j : Label) (hj : ShortShell (eisNorm j)) :
    (eisNorm j = 3 → ∃ m : ℤ, j 0 = j 1 + 3*m) ∧
    (eisNorm j = 4 → ∃ m n : ℤ, j 0 = 2*m ∧ j 1 = 2*n) := by
  have he : eisNorm j ≤ 4 := by unfold ShortShell at hj; omega
  unfold eisNorm at he ⊢
  have hh : j 0 ^ 2 + j 1 ^ 2 ≤ 8 := by nlinarith [sq_nonneg (j 0 + j 1)]
  have h₀ : -2 ≤ j 0 := by nlinarith [sq_nonneg (j 1)]
  have h₁ : j 0 ≤ 2 := by nlinarith [sq_nonneg (j 1)]
  have h₂ : -2 ≤ j 1 := by nlinarith [sq_nonneg (j 0)]
  have h₃ : j 1 ≤ 2 := by nlinarith [sq_nonneg (j 0)]
  constructor
  · intro h
    use (j 0 - j 1) / 3
    interval_cases j 0 <;> interval_cases j 1 <;> norm_num at h <;> norm_num
  · intro h
    use j 0 / 2, j 1 / 2
    interval_cases j 0 <;> interval_cases j 1 <;> norm_num at h <;> norm_num

private lemma short_associate (k l : Label) (hk : ShortShell (eisNorm k))
    (he : eisNorm k = eisNorm l) : ∃ a, eis k = eis a * eis l := by
  have hl : ShortShell (eisNorm l) := he ▸ hk
  have hd : ∃ a : Label, eisMul k (eisConj l) = eisNorm l • a := by
    rcases hl with h|h|h
    · exact ⟨_,by rw [h,one_smul]⟩
    · obtain ⟨m,hm⟩ := (short_coords k hk).1 (he.trans h)
      obtain ⟨n,hn⟩ := (short_coords l (Or.inr (Or.inl h))).1 h
      refine ⟨![k 1*l 1 + 2*m*l 1 + k 1*n + 3*m*n,k 1*n - m*l 1],?_⟩
      rw [h,eisMul_eq]
      funext i
      fin_cases i <;> simp [eisConj,hm,hn] <;> ring
    · obtain ⟨m,n,hm,hn⟩ := (short_coords k hk).2 (he.trans h)
      obtain ⟨p,q,hp,hq⟩ := (short_coords l (Or.inr (Or.inr h))).2 h
      refine ⟨![m*(p+q)+n*q,n*p-m*q],?_⟩
      rw [h,eisMul_eq]
      funext i
      fin_cases i <;> simp [eisConj,hm,hn,hp,hq] <;> ring
  obtain ⟨a,ha⟩ := hd
  have hmul := eis_mul k (eisConj l)
  rw [ha,eis_conj] at hmul
  have hsmul : eis (eisNorm l • a) = (eisNorm l : ℂ) * eis a := by
    simp [eis]; ring
  have hn : eisNorm l ≠ 0 := by unfold ShortShell at hl; omega
  have hsq : conj (eis l) * eis l = (eisNorm l : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, norm_eis_sq, Complex.ofReal_intCast]
  refine ⟨a,?_⟩
  apply mul_left_cancel₀ (show (eisNorm l : ℂ) ≠ 0 by exact_mod_cast hn)
  rw [← mul_assoc, ← hsmul, hmul, mul_assoc, hsq, mul_comm]

variable {T : Torus} {r s : ℂ} {hr : ‖r‖ = 1} {hs : ‖s‖ = 1}

private lemma short_subperiod {j l : Label} (hj : ShortShell (eisNorm j))
    (he : (triRot r hr).lat j = (triRot s hs).lat l) :
    (triRot r hr).Subperiod (triRot s hs) := by
  have hn : eisNorm j = eisNorm l := by
    apply Int.cast_injective (α := ℝ)
    rw [← triRot_shell r hr, ← triRot_shell s hs, he]
  obtain ⟨a,ha⟩ := short_associate l j (hn ▸ hj) hn.symm
  have hz : eis j ≠ 0 := by
    intro h
    have hsq := norm_eis_sq j
    rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hsq
    have hzero : eisNorm j = 0 := by exact_mod_cast hsq.symm
    unfold ShortShell at hj
    omega
  rw [triRot_lat_eis,triRot_lat_eis,ha,← mul_assoc] at he
  have he' := mul_right_cancel₀ hz he
  intro k
  refine ⟨eisMul a k,?_⟩
  rw [triRot_lat_eis,triRot_lat_eis,eis_mul]
  linear_combination eis k * he'

theorem Triangular.aligned_of_short {u : State T} (hu : Triangular u) {k j : Label}
    (hk : T.ak k = (triRot r hr).lat j) (hj : ShortShell (eisNorm j))
    (hne : A u.u k ≠ 0) : Aligned u (triRot r hr) := by
  obtain ⟨s,hs,hsu⟩ := hu.aligned
  obtain ⟨l,hl⟩ := hsu.support (triRot_N s hs) hne
  have he := hk.symm.trans hl
  have hn : eisNorm j = eisNorm l := by
    apply Int.cast_injective (α := ℝ)
    rw [← triRot_shell r hr, ← triRot_shell s hs, he]
  have h₁ := short_subperiod hj he
  have h₂ := short_subperiod (show ShortShell (eisNorm l) from hn ▸ hj) he.symm
  refine ⟨fun m => ?_,h₁.quasiPeriodic hsu.2⟩
  obtain ⟨n,hn⟩ := hsu.1 m
  obtain ⟨j,hj⟩ := h₂ n
  exact ⟨j,hn.trans hj⟩

end
end Vortex
