import ExactCertificates.SeedWaves
import ExactCertificates.SeedValues

/-!
# Reading the certified initial values

The two transposed columns cover the complete zero-pole contribution
through node 85. All other columns need only the 76 Taylor centers.
-/

namespace TriangularVortexLattices.ExactCertificates.Compact.Radial
open SQC Bounds Pole Quadrature
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

def seedBox (p : SeedData) (i j : ℕ) : RB :=
  if j < 54 then seedPackedB (p (i/20)) 1680 (i%20) j
  else seedPackedB (p (8+i/54)) 1680 (j-54) (i%54)

private theorem seedBox_mem {p : SeedData} (hp : SeedValid 0 1680 p)
    {i j : ℕ} (hi : i < 184) (hj : j < 56) (hij : j < 54 → i < 152) :
    (seedBox p i j).Mem
      (bandSum true (which j) (Bounds.freq j) (seedTime (i/2)) (i%2)).re := by
  rw [samples_seed_eq,seedBox]
  split
  · rename_i h
    have hx := hp.block_mem (i/20) (i%20) j (by omega) (by omega) h
    simpa only [seedX,seedY,ite_eq_left (show i/20 < 8 by omega),
      show 20*(i/20)+i%20 = i by omega] using hx
  · rename_i h
    have hx := hp.block_mem (8+i/54) (j-54) (i%54) (by omega) (by omega) (by omega)
    simp only [seedX,seedY,ite_eq_right (show ¬8+i/54 < 8 by omega),
      ite_eq_left (show j-54 < 2 by omega),show 54+(j-54)=j by omega,
      show 54*(8+i/54-8)+i%54 = i by omega,ite_eq_left hi] at hx
    simpa only [mul_comm (densityTerm _ j) (seedTerm _ i)] using hx

def SeedMatched (p : SeedData) : Prop :=
  (∀ i : Fin 152, ∀ j : Fin 54, seedMid i.val j.val = (seedBox p i.val j.val).mid) ∧
  (∀ i : Fin 184, ∀ k : Fin 2, seedMid i.val (54+k.val) = (seedBox p i.val (54+k.val)).mid)

private theorem seedRaw_eq {p : SeedData} (hc : SeedMatched p)
    {i j : ℕ} (hi : i < 184) (hj : j < 56) (hij : j < 54 → i < 152) :
    seedRaw i j = (seedBox p i j).widen (bandRadius true (i%2)) := by
  have he : seedMid i j = (seedBox p i j).mid := by
    by_cases h : j < 54
    · exact hc.1 ⟨i,hij h⟩ ⟨j,h⟩
    · have ht := hc.2 ⟨i,hi⟩ ⟨j-54,by omega⟩
      simpa only [show 54+(j-54) = j by omega] using ht
  rw [seedRaw,he,RB.widen]
  have hr : (seedBox p i j).rad = 1680 * (seedProductRadius+1) + 1 := by
    unfold seedBox
    split <;> rfl
  rw [hr]
  rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h <;> rw [h] <;> rfl

private theorem freq_limit : ∀ j : Fin 56, Bounds.freq j.val ≤ 85 := by decide +kernel

private theorem seedTime_range {r : ℕ} (hr : r < 92) :
    0 ≤ seedTime r ∧ seedTime r ≤ 85 := by
  unfold seedTime
  split
  · rename_i hs
    have hr' : (r:ℝ) ≤ 7 := by exact_mod_cast (show r ≤ 7 by omega)
    exact ⟨by positivity,by linarith⟩
  · exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show r-6 ≤ 85 by omega)⟩

private theorem seedRaw_mem {p : SeedData} (hp : SeedValid 0 1680 p) (hc : SeedMatched p)
    {r j k : ℕ} (hr : r < 92) (hj : j < 56) (hij : j < 54 → r < 76) (hk : k ≤ 1) :
    (seedRaw (2*r+k) j).Mem
      (iteratedDeriv k (poleDual (which j) (Bounds.freq j)) (seedTime r)) := by
  have hi : 2*r+k < 184 := by omega
  have hh : j < 54 → 2*r+k < 152 := by omega
  have he := seedBox_mem hp hi hj hh
  rw [seedRaw_eq hc hi hj hh,show (2*r+k)%2 = k by omega]
  rw [show (2*r+k)/2 = r by omega, show (2*r+k)%2 = k by omega] at he
  have ht := seedTime_range hr
  exact RB.mem_widen _ he
    (band_derivative_scaled true (which j) k (Int.natCast_nonneg (Bounds.freq j))
      (by exact_mod_cast freq_limit ⟨j,hj⟩) ht.1 ht.2)

private theorem seedTime_center (i : Panel) : seedTime i.val = center i := by
  unfold seedTime center center8
  split
  · push_cast
    ring
  · rw [Nat.cast_sub (by omega : 6 ≤ i.val)]
    push_cast
    ring

private theorem seed_zero_col (j : Order) :
    54 ≤ seedCol j 0 ∧ seedCol j 0 < 56 ∧ which (seedCol j 0) = j ∧
    (Bounds.freq (seedCol j 0) : ℤ) = 0 := by
  cases j <;> decide +kernel

private theorem seed_nonzero_col (j : Order) : ∀ n ∈ finiteNodes, n ∉ coreNodes →
    seedCol j n < 56 ∧ which (seedCol j n) = j ∧ (Bounds.freq (seedCol j n) : ℤ) = n := by
  cases j <;> decide +kernel

theorem seed_mem_of_checks {p : SeedData} (hp : SeedValid 0 1680 p) (hc : SeedMatched p)
    (j : Order) {n : ℤ} (hn : n = 0 ∨ n ∈ finiteNodes ∧ n ∉ coreNodes)
    (i : Panel) {k : ℕ} (hk : k ≤ 1) :
    (seed j n i k).Mem (iteratedDeriv k (poleDual j n) (center i)) := by
  have hcol : seedCol j n < 56 ∧ which (seedCol j n) = j ∧ (Bounds.freq (seedCol j n) : ℤ) = n := by
    rcases hn with rfl|⟨hn,h'⟩
    · exact (seed_zero_col j).2
    · exact seed_nonzero_col j n hn h'
  have h := seedRaw_mem hp hc (r := i.val) (by omega) hcol.1 (fun _ => i.isLt) hk
  rw [seedTime_center,hcol.2.1,hcol.2.2] at h
  exact h

private theorem seed_zero_rows : ∀ m ∈ finiteNodes, seedRow m < 92 ∧
    (m = 1 ∨ 8 ≤ seedRow m ∧ ((seedRow m - 6 : ℕ) : ℤ) = m) := by
  decide +kernel

theorem seedZero_mem_of_checks {p : SeedData} (hp : SeedValid 0 1680 p) (hc : SeedMatched p)
    (j : Order) {m : ℤ} (hm : m ∈ finiteNodes) {k : ℕ} (hk : k ≤ 1) :
    (seedZero j m k).Mem (iteratedDeriv k (poleDual j 0) m) := by
  obtain ⟨hr,he⟩ := seed_zero_rows m hm
  obtain ⟨hl,hu,hj,hn⟩ := seed_zero_col j
  have h := seedRaw_mem hp hc hr hu (by omega) hk
  have ht : seedTime (seedRow m) = m := by
    rcases he with rfl|⟨ha,hb⟩
    · norm_num [seedTime,seedRow]
    · rw [seedTime,ite_eq_right (not_lt.mpr ha),← Int.cast_natCast,hb]
  rw [ht,hj,hn] at h
  exact h

end TriangularVortexLattices.ExactCertificates.Compact.Radial
