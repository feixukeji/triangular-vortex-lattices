module

public import TriangularVortexLattices
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Tauto

/-!
# Shell arithmetic and rational certificates

The shell set and the enlarged interpolation set in §3.1 are sets of
positive integers. The tests on finite sets use kernel reduction. Splitting
36 into 4 and 9 keeps the tables of coordinate pairs small.
-/

@[expose] public section

namespace TriangularVortexLattices.ExactCertificates

noncomputable section

/-- Residue classes used by the interpolation scheme. -/
def residues : Finset ℤ := {0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31}

def nodes : Set ℤ := {n | 0 < n ∧ n % 36 ∈ residues}

def shells : Set ℤ := {n | 0 < n ∧ ∃ i j : ℤ, triNorm i j = n}

private theorem finite_residue {m : ℕ} (hm : 0 < m) (i : ℤ) :
    ∃ k : Fin m, (k.val : ℤ) = i % m := by
  have h₀ : 0 ≤ i % m := Int.emod_nonneg _ (by positivity)
  have h₁ : i % m < m := Int.emod_lt_of_pos _ (by positivity)
  exact ⟨⟨(i % m).toNat, by omega⟩, Int.toNat_of_nonneg h₀⟩

private theorem norm_reduce {m : ℕ} (hm : 0 < m) (i j : ℤ) :
    ∃ a b : Fin m, triNorm i j % m = triNorm a.val b.val % m := by
  obtain ⟨a, ha⟩ := finite_residue hm i
  obtain ⟨b, hb⟩ := finite_residue hm j
  refine ⟨a, b, ?_⟩
  rw [ha, hb]
  have hi := (Int.mod_modEq i m).symm
  have hj := (Int.mod_modEq j m).symm
  exact (((hi.pow 2).add (hi.mul hj)).add (hj.pow 2)).eq

theorem triNorm_mod_4 (i j : ℤ) : triNorm i j % 4 ∈ ({0, 1, 3} : Finset ℤ) := by
  have h : ∀ a b : Fin 4, triNorm a.val b.val % 4 ∈ ({0, 1, 3} : Finset ℤ) := by
    decide +kernel
  obtain ⟨a, b, hab⟩ := norm_reduce (m := 4) (by decide) i j
  exact hab.symm ▸ h a b

theorem triNorm_mod_9 (i j : ℤ) :
    triNorm i j % 9 ∈ ({0, 1, 3, 4, 7} : Finset ℤ) := by
  have h : ∀ a b : Fin 9, triNorm a.val b.val % 9 ∈ ({0, 1, 3, 4, 7} : Finset ℤ) := by
    decide +kernel
  obtain ⟨a, b, hab⟩ := norm_reduce (m := 9) (by decide) i j
  exact hab.symm ▸ h a b

/-- Every triangular norm, with signed coordinates of arbitrary size, hits
one of the fifteen residues in the paper. -/
theorem triNorm_mod_36 (i j : ℤ) : triNorm i j % 36 ∈ residues := by
  have h : ∀ k : Fin 36, (k.val : ℤ) % 4 ∈ ({0, 1, 3} : Finset ℤ) →
      (k.val : ℤ) % 9 ∈ ({0, 1, 3, 4, 7} : Finset ℤ) → (k.val : ℤ) ∈ residues := by
    decide +kernel
  obtain ⟨k, hk⟩ := finite_residue (m := 36) (by decide) (triNorm i j)
  have h₄ : (k.val : ℤ) % 4 = triNorm i j % 4 := by omega
  have h₉ : (k.val : ℤ) % 9 = triNorm i j % 9 := by omega
  have hmem := h k (h₄.symm ▸ triNorm_mod_4 i j) (h₉.symm ▸ triNorm_mod_9 i j)
  rw [hk] at hmem
  exact hmem

theorem shells_subset_nodes : shells ⊆ nodes := by
  rintro n ⟨hn, i, j, rfl⟩
  exact ⟨hn, triNorm_mod_36 i j⟩

theorem two_not_shell : (2 : ℤ) ∉ shells := by
  intro h
  have := (shells_subset_nodes h).2
  exact (by decide : (2 : ℤ) % 36 ∉ residues) this

/-- True-shell correction in §6.1 starts no earlier than node 40. -/
theorem nodes_le_39_iff_shells (n : ℤ) (hn : n ≤ 39) : n ∈ nodes ↔ n ∈ shells := by
  refine ⟨fun h => ?_, fun h => shells_subset_nodes h⟩
  have htab : ∀ k : Fin 40, (k.val : ℤ) % 36 ∈ residues →
      ∃ a b : Fin 7, triNorm a.val b.val = k.val := by decide +kernel
  have hn₀ := h.1
  let k : Fin 40 := ⟨n.toNat, by omega⟩
  have hk : (k.val : ℤ) = n := Int.toNat_of_nonneg hn₀.le
  obtain ⟨a, b, hab⟩ := htab k (by rw [hk]; exact h.2)
  exact ⟨hn₀, a.val, b.val, hab.trans hk⟩

theorem forty_is_extra : (40 : ℤ) ∈ nodes ∧ (40 : ℤ) ∉ shells := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  rintro ⟨_, i, j, he⟩
  have htab : ∀ a b : Fin 16, triNorm a.val b.val % 16 ≠ 40 % 16 := by decide +kernel
  obtain ⟨a, b, hab⟩ := norm_reduce (m := 16) (by decide) i j
  rw [he] at hab
  exact htab a b hab.symm

theorem triNorm_coord_sq_le (i j : ℤ) :
    3 * i ^ 2 ≤ 4 * triNorm i j ∧ 3 * j ^ 2 ≤ 4 * triNorm i j := by
  unfold triNorm
  constructor <;> nlinarith [sq_nonneg (i + 2*j), sq_nonneg (2*i + j)]

theorem square_mem_shells {m : ℤ} (hm : 0 < m) : m ^ 2 ∈ shells :=
  ⟨by positivity, m, 0, by simp [triNorm]⟩

/-- Multiplying two Eisenstein integers in the basis (1, exp(iπ/3)). -/
theorem triNorm_mul (i j k l : ℤ) :
    triNorm (i*k - j*l) (i*l + j*k + j*l) = triNorm i j * triNorm k l := by
  unfold triNorm
  ring

theorem shells_mul {n m : ℤ} (hn : n ∈ shells) (hm : m ∈ shells) : n*m ∈ shells := by
  obtain ⟨hn, i, j, rfl⟩ := hn
  obtain ⟨hm, k, l, rfl⟩ := hm
  exact ⟨mul_pos hn hm, _, _, triNorm_mul i j k l⟩

/-- The 37 finite interpolation nodes in §8. -/
def finiteNodes : Finset ℤ :=
  (Finset.Icc (1 : ℤ) 86).filter (fun n => n % 36 ∈ residues)

theorem mem_finiteNodes (n : ℤ) : n ∈ finiteNodes ↔ n ∈ nodes ∧ n ≤ 86 := by
  simp only [finiteNodes, Finset.mem_filter, Finset.mem_Icc, nodes, Set.mem_ofPred_eq]
  have h : 1 ≤ n ↔ 0 < n := by omega
  rw [h]
  tauto

theorem finiteNodes_check :
    finiteNodes.card = 37 ∧ (85 : ℤ) ∈ finiteNodes ∧ (86 : ℤ) ∉ finiteNodes ∧
      (87 : ℤ) % 36 ∉ residues ∧ (88 : ℤ) % 36 ∈ residues := by decide +kernel

/-- Section 3.1. The rational functions use the paper's order of arguments. -/
def D (s t : ℝ) : ℝ := s + (1 - s) * t

def U (s t : ℝ) : ℝ := t / D s t

def W (s t : ℝ) : ℝ := (t - 1) ^ 2 / D s t - p s

theorem le_D {s t : ℝ} (hs1 : s ≤ 1) (ht : 0 ≤ t) : s ≤ D s t :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs1) ht)

theorem D_pos {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 ≤ t) :
    0 < D s t := hs.trans_le (le_D hs1 ht)

@[simp] theorem D_one (s : ℝ) : D s 1 = 1 := by simp [D]
@[simp] theorem U_zero (s : ℝ) : U s 0 = 0 := by simp [U]
@[simp] theorem U_one (s : ℝ) : U s 1 = 1 := by simp [U]
@[simp] theorem W_one (s : ℝ) : W s 1 = -p s := by simp [W]

theorem C_sub_U (v : ℝ) {s t : ℝ} (hD : D s t ≠ 0) :
    C v s - U s t = s * (v - t) + s * (1 - s) * W s t := by
  unfold C U W
  field_simp
  unfold D
  ring

theorem U_sub_U {s t T : ℝ} (hD : D s t ≠ 0) (hD' : D s T ≠ 0) :
    U s T - U s t = s * (T - t) / (D s T * D s t) := by
  unfold U
  field_simp
  unfold D
  ring

theorem U_bounds {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 ≤ t) :
    0 ≤ U s t ∧ U s t ≤ max 1 t := by
  have hd := D_pos hs hs1 ht
  refine ⟨div_nonneg ht hd.le, (div_le_iff₀ hd).mpr ?_⟩
  rcases le_total t 1 with h | h
  · rw [max_eq_left h, one_mul]
    unfold D
    nlinarith
  · rw [max_eq_right h]
    have h1 : 1 ≤ D s t := by unfold D; nlinarith
    exact le_mul_of_one_le_right ht h1

theorem scaled_W_bounds {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 ≤ t) :
    |s * (1 - s) * W s t| ≤ 1 + t ^ 2 := by
  have hD := D_pos hs hs1 ht
  have hw : 0 ≤ s * (1 - s) := mul_nonneg hs.le (sub_nonneg.mpr hs1)
  have hw' : s * (1 - s) ≤ s := by nlinarith
  have hp : s * (1 - s) * p s ≤ 1 :=
    (mul_le_of_le_one_left (p_nonneg hs.le) (hw'.trans hs1)).trans
      ((p_le_sum hs.le hs1).trans (by norm_num))
  have hfrac : s * (1 - s) * ((t - 1) ^ 2 / D s t) ≤ (t - 1) ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hD, mul_comm _ (D s t)]
    exact mul_le_mul_of_nonneg_right (hw'.trans (le_D hs1 ht)) (sq_nonneg _)
  have hnonneg := mul_nonneg hw (div_nonneg (sq_nonneg (t - 1)) hD.le)
  rw [W, mul_sub, abs_le]
  constructor <;> nlinarith [mul_nonneg hw (p_nonneg hs.le)]

end
end TriangularVortexLattices.ExactCertificates
