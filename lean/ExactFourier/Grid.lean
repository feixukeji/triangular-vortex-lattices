import ExactFourier.Eisenstein

/-!
# Fine triangular shifts and character orthogonality

For Γ of area one, the translates lie on the finer lattice Γ / conj η.
Checking that K representatives there are distinct modulo Γ suffices because
the index is the norm of η.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate Classical

namespace Vortex
noncomputable section

set_option maxHeartbeats 500000

variable {K : ℕ} {r : ℂ} {hr : ‖r‖ = 1} {a : Label} {d : Fin K → ℂ}

/-- Each fine-lattice coset appears once. The completeness assertion is
derived below from the index, independently of the ordering. -/
structure InterlaceGrid (S : Torus) (a : Label) (d : Fin K → ℂ) : Prop where
  pos : 0 < K
  index : eisNorm a = (K : ℤ)
  inside : ∀ i, ∃ j, conj (eis a) * d i = S.lat j
  distinct : ∀ i l, (∃ j, d i - d l = S.lat j) → i = l

private lemma grid_class_eq {x y : ℂ} {k m : Label} (hn : eis a ≠ 0)
    (hx : conj (eis a) * x = (triRot r hr).lat k)
    (hy : conj (eis a) * y = (triRot r hr).lat m) :
    (Submodule.Quotient.mk k : EisQuotient (eisConj a)) = Submodule.Quotient.mk m ↔
      ∃ j, x - y = (triRot r hr).lat j := by
  rw [Submodule.Quotient.eq, LinearMap.mem_range]
  apply exists_congr
  intro j
  rw [← (triRot_lat_injective r hr).eq_iff, triRot_lat_mul, eis_conj, sub_eq_add_neg,
    lat_add, lat_neg, ← hx, ← hy, ← sub_eq_add_neg, ← mul_sub,
    (mul_right_injective₀ (show conj (eis a) ≠ 0 by simpa using hn)).eq_iff, eq_comm]

private theorem eis_card (hK : 0 < K) (ha : eisNorm a = K) :
    Nonempty (Fin K ≃ EisQuotient (eisConj a)) := by
  have h := eis_quotient_card hK ((eisNorm_conj a).trans ha)
  have : Finite (EisQuotient (eisConj a)) := (Nat.card_pos_iff.mp (h ▸ hK)).2
  let _ := Fintype.ofFinite (EisQuotient (eisConj a))
  rw [Nat.card_eq_fintype_card] at h
  exact ⟨(Fintype.equivFinOfCardEq h).symm⟩

theorem exists_interlaceGrid (r : ℂ) (hr : ‖r‖ = 1) (hK : 0 < K) (ha : eisNorm a = K) :
    ∃ d : Fin K → ℂ, InterlaceGrid (triRot r hr) a d := by
  obtain ⟨e⟩ := eis_card hK ha
  choose b hb using fun i => Submodule.Quotient.mk_surjective _ (e i)
  let d i := (triRot r hr).lat (b i) / conj (eis a)
  have hn := eis_ne_zero hK ha
  have h (i) : conj (eis a) * d i = (triRot r hr).lat (b i) :=
    mul_div_cancel₀ _ (by simpa using hn)
  refine ⟨d,hK,ha,fun i => ⟨b i,h i⟩,fun i l hil => e.injective ?_⟩
  rw [← hb, ← hb]
  exact (grid_class_eq hn (h i) (h l)).mpr hil

theorem InterlaceGrid.complete (h : InterlaceGrid (triRot r hr) a d) {z : ℂ}
    (hz : ∃ j, conj (eis a) * z = (triRot r hr).lat j) :
    ∃ i j, d i - z = (triRot r hr).lat j := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨e⟩ := eis_card h.pos h.index
  have hn := eis_ne_zero h.pos h.index
  choose b hb using h.inside
  let f (i : Fin K) := e.symm (Submodule.Quotient.mk (b i))
  have hi : Function.Injective f := by
    intro i l hil
    exact h.distinct i l ((grid_class_eq hn (hb i) (hb l)).mp (e.symm.injective hil))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hi (e.symm (Submodule.Quotient.mk k))
  exact ⟨i,(grid_class_eq hn (hb i) hk).mp (e.symm.injective hi)⟩

lemma mode_mul_commute (a z w : ℂ) : mode (a * z) w = mode z (conj a * w) := by
  rw [mode, mode, crs, crs, map_mul, mul_comm (conj a), mul_assoc (conj z)]

lemma mode_div_commute (a z w : ℂ) : mode (z / a) w = mode z (w / conj a) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm z, mode_mul_commute, map_inv₀, mul_comm]

lemma mode_swap_eq_one {z w : ℂ} (h : mode z w = 1) : mode w z = 1 := by
  rw [mode, crs_antisymm z w, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
  exact (congrArg Inv.inv h).trans inv_one

lemma tri_mode_lat (r : ℂ) (hr : ‖r‖ = 1) (j k : Label) :
    mode ((triRot r hr).lat j) ((triRot r hr).lat k) = 1 := by
  simpa only [ak, triRot_N, Nat.cast_one, div_one] using (triRot r hr).mode_lat j k

theorem InterlaceGrid.sum_mode (h : InterlaceGrid (triRot r hr) a d)
    {z : ℂ} (hz : ∃ l, z = (triRot r hr).lat l) :
    ∑ i, mode z (d i) = if ∃ j, z = eis a * (triRot r hr).lat j then (K : ℂ) else 0 := by
  split
  · rename_i hex
    obtain ⟨j,rfl⟩ := hex
    have he (i : Fin K) : mode (eis a * (triRot r hr).lat j) (d i) = 1 := by
      obtain ⟨l,hl⟩ := h.inside i
      rw [mode_mul_commute, hl, tri_mode_lat]
    simp [he]
  · rename_i hnot
    by_contra hne
    apply hnot
    have hn := eis_ne_zero h.pos h.index
    suffices ∀ k, mode (z / eis a) ((triRot r hr).lat k) = 1 by
      obtain ⟨j,hj⟩ := ((triRot r hr).forall_mode_lat_iff _).mp this
      rw [ak, triRot_N, Nat.cast_one, div_one, div_eq_iff hn, mul_comm] at hj
      exact ⟨j,hj⟩
    intro k
    rw [mode_div_commute]
    let x := (triRot r hr).lat k / conj (eis a)
    have hx : conj (eis a) * x = (triRot r hr).lat k := mul_div_cancel₀ _ (by simpa using hn)
    have hex (i : Fin K) : ∃ l j, d l - (d i + x) = (triRot r hr).lat j := by
      obtain ⟨m,hm⟩ := h.inside i
      exact h.complete ⟨m+k,by rw [mul_add, hm, hx, lat_add]⟩
    choose f b hb using hex
    have hi : Function.Injective f := by
      intro i l hil
      apply h.distinct
      use b l - b i
      rw [sub_eq_add_neg (b l), lat_add, lat_neg, ← hb, ← hb, hil]
      abel
    let e := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
    have he (i : Fin K) : mode z (d (e i)) = mode z x * mode z (d i) := by
      obtain ⟨l,hl⟩ := hz
      rw [show d (e i) = (triRot r hr).lat (b i) + (d i + x) from sub_eq_iff_eq_add.mp (hb i),
        mode_add, mode_add, hl, tri_mode_lat, one_mul, mul_comm]
    apply mul_right_cancel₀ hne
    rw [one_mul, Finset.mul_sum, ← e.sum_comp (fun i => mode z (d i))]
    exact Finset.sum_congr rfl (fun i _ => (he i).symm)

end
end Vortex
