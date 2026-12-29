import ExactFourier.Recover

/-!
# Geometric classification for three, four and seven components

Take character tables on a triangle, a rhombus, or a hexagon with its centre.
Their nonzero differences have norms 1, 3 or 4, avoiding divisibility by K
in the relevant case. The resulting interpolation theorem gives all shifts.

For seven components the characters at (1,1) and (2,-1) are orthogonal.
Their expansions can overlap in only one column, forcing one of the two
coefficients there to vanish. The remaining expansions have a single term,
and identify one of the two index-seven lattices.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {K : ℕ} {T S : Torus} {d : Fin K → ℂ} {B : Fin K → Label}

private def triangle : Fin 3 → Label := ![![0,0],![1,0],![0,1]]
private def rhombus : Fin 4 → Label := ![![0,0],![1,0],![0,1],![1,1]]
private def hexagon : Fin 7 → Label :=
  ![![0,0],![1,0],![0,1],![-1,1],![-1,0],![0,-1],![1,-1]]

private theorem force_phase (h : PhaseBasis S d B) (h0 : ∃ i, d i = 0)
    (hv : ∀ k, ¬ (K : ℤ) ∣ eisNorm k → phaseSum S d Finset.univ k = 0)
    (x : Label) (hx : phaseSum S d Finset.univ x = 0)
    (k : Label) (j : Fin K) {p : Label} (hp : k - B j = p)
    (hb : ∀ l, l ≠ j → k - B l = x ∨ ¬ (K : ℤ) ∣ eisNorm (k - B l)) :
    ∀ i, mode (S.lat p) (d i) = 1 := by
  rw [← hp]
  apply h.single h0 k j
  intro l hl
  rcases hb l hl with he|hn
  · rw [he,hx]
  · exact hv _ hn

private theorem interlaced_three (U : Fin 3 → State T)
    (htri : ∀ i, Triangular (U i)) (ht : TotalShells U) : Interlaced U := by
  obtain ⟨r,hr,u,d,hu,hd,h0,h,hv⟩ := ht.phaseBasis (by decide) htri triangle
    (by unfold ShortShell; decide)
  refine ⟨r,hr,![1,1],d,u,hu,?_,hd⟩
  apply h.grid (by decide) _ (by decide)
  · exact force_phase h h0 hv ![1,0] (hv _ (by decide)) ![1,1] 0 (by decide) (by decide)
  · exact force_phase h h0 hv ![1,0] (hv _ (by decide)) ![-1,2] 0 (by decide) (by decide)

private theorem interlaced_four (U : Fin 4 → State T)
    (htri : ∀ i, Triangular (U i)) (ht : TotalShells U) : Interlaced U := by
  obtain ⟨r,hr,u,d,hu,hd,h0,h,hv⟩ := ht.phaseBasis (by decide) htri rhombus
    (by unfold ShortShell; decide)
  refine ⟨r,hr,![2,0],d,u,hu,?_,hd⟩
  apply h.grid (by decide) _ (by decide)
  · exact force_phase h h0 hv ![1,0] (hv _ (by decide)) ![2,0] 0 (by decide) (by decide)
  · exact force_phase h h0 hv ![1,0] (hv _ (by decide)) ![0,2] 0 (by decide) (by decide)

private lemma hexagon_split {d : Fin 7 → ℂ} (h : PhaseBasis S d hexagon)
    (hv : ∀ k, ¬ (7 : ℤ) ∣ eisNorm k → phaseSum S d Finset.univ k = 0) :
    phaseSum S d Finset.univ ![3,-1] = 0 ∨ phaseSum S d Finset.univ ![2,1] = 0 := by
  let k : Label := ![1,1]
  let l : Label := ![2,-1]
  have hkl : ¬ (7 : ℤ) ∣ eisNorm (k - l) := by decide
  have hpair : ∀ j : Fin 7, j ≠ 4 →
      (¬ (7 : ℤ) ∣ eisNorm (hexagon j - l)) ∨ (¬ (7 : ℤ) ∣ eisNorm (k - hexagon j)) := by decide
  have he := h.correlation k l
  rw [hv _ hkl, Finset.sum_eq_single (4 : Fin 7)] at he
  · rw [show hexagon 4 - l = -(![3,-1] : Label) by decide,
      show k - hexagon 4 = (![2,1] : Label) by decide,phaseSum_neg] at he
    simpa using (mul_eq_zero.mp he.symm)
  · intro j _ hj
    rcases hpair j hj with hj'|hj'
    · rw [hv _ hj',zero_mul]
    · rw [hv _ hj',zero_div,mul_zero]
  · simp

private theorem interlaced_seven (U : Fin 7 → State T)
    (htri : ∀ i, Triangular (U i)) (ht : TotalShells U) : Interlaced U := by
  obtain ⟨r,hr,u,d,hu,hd,h0,h,hv⟩ := ht.phaseBasis (by decide) htri hexagon
    (by unfold ShortShell; decide)
  rcases hexagon_split h hv with hp|hq
  · refine ⟨r,hr,![3,-2],d,u,hu,?_,hd⟩
    apply h.grid (by decide) _ (by decide)
    · exact force_phase h h0 hv ![3,-1] hp ![2,-1] 3 (by decide) (by decide)
    · exact force_phase h h0 hv ![3,-1] hp ![2,0] 5 (by decide) (by decide)
  · refine ⟨r,hr,![3,-1],d,u,hu,?_,hd⟩
    apply h.grid (by decide) _ (by decide)
    · exact force_phase h h0 hv ![2,1] hq ![2,0] 3 (by decide) (by decide)
    · exact force_phase h h0 hv ![2,1] hq ![1,1] 5 (by decide) (by decide)

/-- Geometric part of the equality classification in the open coupling
interval. The integer part of the total shell constraint already suffices. -/
theorem interlaced_of_shells (U : Fin K → State T) (hK : K = 3 ∨ K = 4 ∨ K = 7)
    (htri : ∀ i, Triangular (U i)) (h : TotalShells U) : Interlaced U := by
  rcases hK with rfl|rfl|rfl
  · exact interlaced_three U htri h
  · exact interlaced_four U htri h
  · exact interlaced_seven U htri h

theorem interlaced_iff_shells (U : Fin K → State T) (hK : K = 3 ∨ K = 4 ∨ K = 7) :
    Interlaced U ↔ (∀ i, Triangular (U i)) ∧ TotalShells U :=
  ⟨fun h => ⟨h.triangular,h.totalShells⟩,fun h => interlaced_of_shells U hK h.1 h.2⟩

end
end Vortex
