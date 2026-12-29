import ExactFourier.PhaseBasis

/-!
# Recovering the orientation from short-shell cancellation

The differences of K chosen test sites have short norm prime to the
prescribed divisibility condition. Components in any one orientation thus
supply K orthogonal columns. Their count forces a single orientation.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate Classical

namespace Vortex
noncomputable section

set_option maxHeartbeats 650000

variable {K : ℕ} {T : Torus} {U : Fin K → State T} {r : ℂ} {hr : ‖r‖ = 1}
    {u : State T} {d : Fin K → ℂ} {B : Fin K → Label}

private theorem TotalShells.cancel (ht : TotalShells U) (hu : Aligned u (triRot r hr))
    (s : Finset (Fin K)) (hd : ∀ i ∈ s, Translated u (U i) (d i))
    (j : Label) (hj : ¬ (K : ℤ) ∣ eisNorm j)
    (hout : ∀ k, T.ak k = (triRot r hr).lat j → ∀ i, A (U i).u k ≠ 0 → i ∈ s) :
    phaseSum (triRot r hr) d s j = 0 := by
  obtain ⟨k,hk⟩ := hu.1.ak j
  rw [ak,triRot_N,Nat.cast_one,div_one] at hk
  have hz : totalAmp U k = 0 := by
    by_contra hn
    obtain ⟨n,he⟩ := ht k hn
    rw [sk,← hk,triRot_shell] at he
    exact hj ⟨n,by exact_mod_cast he⟩
  apply mul_right_cancel₀ (hu.A_ne_zero (triRot_N r hr) hk.symm)
  rw [zero_mul,← hz,totalAmp,phaseSum,Finset.sum_mul]
  refine (Finset.sum_congr rfl (g := fun i => A (U i).u k) ?_).trans
    (Finset.sum_subset (Finset.subset_univ s) ?_)
  · intro i hi
    rw [(hd i hi).A_eq, hk]
  · intro i _ h
    by_contra hn
    exact h (hout k hk.symm i hn)

theorem TotalShells.phaseBasis (ht : TotalShells U) (hK : 0 < K)
    (htri : ∀ i, Triangular (U i)) (B : Fin K → Label)
    (hB : ∀ j l, j ≠ l → ShortShell (eisNorm (B l - B j)) ∧
      ¬ (K : ℤ) ∣ eisNorm (B l - B j)) :
    ∃ (r : ℂ) (hr : ‖r‖ = 1) (u : State T) (d : Fin K → ℂ),
      Aligned u (triRot r hr) ∧ (∀ i, Translated u (U i) (d i)) ∧
      (∃ i, d i = 0) ∧ PhaseBasis (triRot r hr) d B ∧
      ∀ j, ¬ (K : ℤ) ∣ eisNorm j → phaseSum (triRot r hr) d Finset.univ j = 0 := by
  let o : Fin K := ⟨0,hK⟩
  obtain ⟨r,hr,hu⟩ := (htri o).aligned
  let S := triRot r hr
  let s := Finset.univ.filter (fun i => Aligned (U i) S)
  have hs (i) : i ∈ s ↔ Aligned (U i) S := by simp [s]
  have hex (i) : ∃ x : ℂ, (i = o → x = 0) ∧ (i ∈ s → Translated (U o) (U i) x) := by
    by_cases h : i = o
    · subst i
      exact ⟨0,fun _ => rfl,fun _ => Translated.refl _⟩
    by_cases h' : i ∈ s
    · obtain ⟨x,hx⟩ := hu.exists_translated ((hs i).mp h') (triRot_N r hr)
      exact ⟨x,fun he => (h he).elim,fun _ => hx⟩
    · exact ⟨0,fun _ => rfl,fun he => (h' he).elim⟩
  choose d hd₀ hd using hex
  have ho (j l) (h : j ≠ l) : phaseSum S d s (B l - B j) = 0 := by
    obtain ⟨hshort,hdiv⟩ := hB j l h
    exact ht.cancel hu s hd _ hdiv (fun _ hk i hi =>
      (hs i).mpr ((htri i).aligned_of_short hk hshort hi))
  obtain ⟨hall,hframe⟩ := phaseBasis_of_orthogonal (triRot_N r hr) ⟨o,(hs o).mpr hu⟩ ho
  rw [hall] at hd
  refine ⟨r,hr,U o,d,hu,fun i => hd i (Finset.mem_univ _),⟨o,hd₀ o rfl⟩,hframe,?_⟩
  exact fun j hj => ht.cancel hu _ hd j hj (fun _ _ _ _ => Finset.mem_univ _)

lemma mode_zsmul_left (n : ℤ) (a z : ℂ) : mode (n * a) z = mode a z ^ n := by
  have he : crs ((n:ℂ) * a) z = (n:ℝ) * crs a z := by
    simp [crs,mul_assoc]
  rw [mode,mode,← Complex.exp_int_mul,he]
  push_cast
  ring_nf

lemma mode_from_generators {S : Torus} {z : ℂ}
    (h₀ : mode (S.lat ![1,0]) z = 1)
    (h₁ : mode (S.lat ![0,1]) z = 1) (j : Label) : mode (S.lat j) z = 1 := by
  have he : j = j 0 • (![1,0] : Label) + j 1 • (![0,1] : Label) := by
    funext i
    fin_cases i <;> simp
  conv_lhs => enter [1,2]; rw [he]
  rw [lat_add,lat_zsmul,lat_zsmul,mode_add_left,mode_zsmul_left,mode_zsmul_left,h₀,h₁,
    one_zpow,one_zpow,one_mul]

/-- The two basis values cut out exactly the required fine triangular lattice. -/
theorem PhaseBasis.grid (h : PhaseBasis (triRot r hr) d B) (hK : 0 < K)
    (a : Label) (ha : eisNorm a = K)
    (h₀ : ∀ i, mode ((triRot r hr).lat a) (d i) = 1)
    (h₁ : ∀ i, mode ((triRot r hr).lat ![-a 1,a 0 + a 1]) (d i) = 1) :
    InterlaceGrid (triRot r hr) a d := by
  refine ⟨hK,ha,fun i => ?_,h.distinct⟩
  have he : ∀ j, mode (conj (eis a) * d i) ((triRot r hr).lat j) = 1 := by
    intro j
    apply mode_swap_eq_one
    apply mode_from_generators
    · rw [← mode_mul_commute,← triRot_lat_mul]
      have ha₀ : ![a 0,a 1] = a := by funext t; fin_cases t <;> rfl
      simpa [eisMul_eq,ha₀] using h₀ i
    · rw [← mode_mul_commute,← triRot_lat_mul]
      simpa [eisMul_eq] using h₁ i
  simpa only [ak,triRot_N,Nat.cast_one,div_one] using
    ((triRot r hr).forall_mode_lat_iff _).mp he

end
end Vortex
