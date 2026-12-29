import ExactCertificates.Matrix

/-!
# The three remaining blocks in §8.2

Each operator acts by the actual interpolation entries on the two
components of every node. The operator bounds are column sums over
all output coordinates, including periodic aliases on the tail.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
namespace Interpolation

open Pole

theorem tail_not_core (n : tailNodes) : n.val ∉ coreNodes := by
  have hc : ∀ m ∈ coreNodes, m < 88 := by decide +kernel
  exact fun h => (hc n.val h).not_ge ((tailNodes_iff _).mp n.property).2

theorem finite_node (n : ↥finiteNodes) : n.val ∈ nodes :=
  ((mem_finiteNodes _).mp n.property).1

theorem finite_ne_tail (m : ↥finiteNodes) (n : tailNodes) : m.val ≠ n.val := by
  intro he
  exact n.property.2 (he ▸ m.property)

theorem direct_smooth (n : ℤ) (b : Bool) (k : ℕ) : ContDiff ℝ k (direct n b) := by
  unfold direct
  split
  · exact (periodic_smooth _ _ _).1
  · exact poleColumn_smooth _ _ _

theorem dual_smooth (n : ℤ) (b : Bool) (k : ℕ) : ContDiff ℝ k (dual n b) := by
  unfold dual
  split
  · exact (periodic_smooth _ _ _).2
  · exact (poleBand _ _).spectrum.dual.normalized.smooth _

theorem column_smooth (σ : ℝ) (n : ℤ) (b : Bool) (k : ℕ) : ContDiff ℝ k (column σ n b) :=
  (direct_smooth n b k).add (contDiff_const.mul (dual_smooth n b k))

theorem column_curvature (n : ℤ) (b : Bool) {t : ℝ} (ht : 0 ≤ t) :
    (|iteratedDeriv 2 (direct n b) t| + |iteratedDeriv 2 (dual n b) t|) / 2 ≤ 40145 := by
  unfold direct dual
  split_ifs
  · exact (periodic_curvature _ _ ht).trans (by norm_num)
  · exact (pole_curvature _ _ ht).trans (by norm_num)

theorem column_jet (σ : ℝ) (n : ℤ) (b : Bool) (m : ℤ) :
    profileJet (column σ n b) m = profileJet (direct n b) m + σ • profileJet (dual n b) m :=
  profileJet_signed ((direct_smooth _ _ 1).differentiable (by simp))
    ((dual_smooth _ _ 1).differentiable (by simp)) _

theorem noncore_jet (σ : ℝ) (n : ℤ) (b : Bool) (hn : n ∈ nodes) (hc : n ∉ coreNodes)
    {m : ℤ} (hm : m ∈ nodes) :
    profileJet (column σ n b) m =
      (if m = n then (order b).unit else 0) + σ • profileJet (poleDual (order b) n) m := by
  rw [column_jet, direct, dual, ite_eq_right hc, ite_eq_right hc, direct_jet _ hn.2 hc hm.2]

theorem noncore_off {σ : ℝ} (hσ : |σ| = 1) (n : ℤ) (b : Bool) (hn : n ∈ nodes)
    (hc : n ∉ coreNodes) {m : ℤ} (hm : m ∈ nodes) (hne : m ≠ n) :
    profileJetNorm (column σ n b) m = profileJetNorm (poleDual (order b) n) m := by
  change |(profileJet (column σ n b) m).1| + |(profileJet (column σ n b) m).2| = _
  rw [noncore_jet σ n b hn hc hm, ite_eq_right hne, zero_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
    abs_mul, abs_mul, hσ, one_mul, one_mul]
  rfl

theorem finite_to_tail {σ : ℝ} (hσ : |σ| = 1) (j : FinIndex) :
    let f := column σ j.1 j.2
    Summable (fun m : tailNodes => profileJetNorm f m) ∧
      (∑' m : tailNodes, profileJetNorm f m) ≤ 5/10^19 := by
  by_cases h : j.1.val ∈ coreNodes
  · simpa only [column, direct, dual, ite_eq_left h] using
      (show Summable _ ∧ _ ≤ _ from
        ⟨(periodic_signed_tail hσ (order j.2) j.1).1, (periodic_signed_tail hσ (order j.2) j.1).2.le⟩)
  · have he (m : tailNodes) := noncore_off hσ j.1 j.2 (finite_node j.1) h
      m.property.1 (finite_ne_tail j.1 m).symm
    dsimp only
    simp_rw [he]
    obtain ⟨hs,hu⟩ := pole_tail (order j.2) j.1
    exact ⟨hs,hu.trans (e₀_bound.le.trans (by norm_num))⟩

variable {ι : Type}

def rowData (a : ι → ℤ) (f : ℝ → ℝ) (i : ι × Bool) : ℝ := coordinate f (a i.1) i.2

theorem row_sum (a : ι → ℤ) (f : ℝ → ℝ) (i : ι) :
    (∑' b, |rowData a f (i,b)|) = profileJetNorm f (a i) := by
  rw [tsum_fintype, Fintype.sum_bool, add_comm]
  rfl

theorem row_summable (a : ι → ℤ) (f : ℝ → ℝ)
    (hs : Summable (fun m => profileJetNorm f (a m))) :
    Summable (fun i => |rowData a f i|) := by
  rw [summable_prod_of_nonneg (fun _ => abs_nonneg _)]
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  simp_rw [row_sum]
  exact hs

def rows (a : ι → ℤ) (f : ℝ → ℝ) (hs : Summable (fun m => profileJetNorm f (a m))) :
    Coeff (ι × Bool) := ⟨rowData a f, coeff_mem (row_summable a f hs)⟩

theorem rows_norm (a : ι → ℤ) (f : ℝ → ℝ) (hs : Summable (fun m => profileJetNorm f (a m))) :
    ‖rows a f hs‖ = ∑' m, profileJetNorm f (a m) := by
  rw [← (coeff_norm (rows a f hs)).tsum_eq]
  change (∑' i, |rowData a f i|) = _
  rw [(row_summable a f hs).tsum_prod]
  simp_rw [row_sum]

def finiteRows (f : ℝ → ℝ) : Coeff FinIndex :=
  rows (fun n : ↥finiteNodes => n.val) f (hasSum_fintype _).summable

theorem finiteRows_norm (f : ℝ → ℝ) :
    ‖finiteRows f‖ = ∑ m ∈ finiteNodes, profileJetNorm f m := by
  rw [finiteRows, rows_norm, tsum_fintype]
  exact Finset.sum_finset_coe (profileJetNorm f) finiteNodes

def tailRows (f : ℝ → ℝ) (hs : Summable fun m : tailNodes => profileJetNorm f m) :
    Coeff TailIndex := rows (fun n : tailNodes => n.val) f hs

theorem tailRows_norm (f : ℝ → ℝ) (hs : Summable fun m : tailNodes => profileJetNorm f m) :
    ‖tailRows f hs‖ = ∑' m : tailNodes, profileJetNorm f m := rows_norm _ _ _

def transfer (j : TailIndex) := poleDual (order j.2) j.1

def Bcol (j : TailIndex) : Coeff FinIndex := finiteRows (transfer j)

def Ecol (j : TailIndex) : Coeff TailIndex :=
  tailRows (transfer j) (pole_tail (order j.2) j.1).1

def Ccol (σ : ℝ) (hσ : |σ| = 1) (j : FinIndex) : Coeff TailIndex :=
  tailRows (column σ j.1 j.2) (finite_to_tail hσ j).1

theorem Bcol_norm (j : TailIndex) : ‖Bcol j‖ ≤ 68000 := by
  rw [Bcol, finiteRows_norm]
  exact (Pole.finite_sum _ _).le

theorem Ecol_norm (j : TailIndex) : ‖Ecol j‖ ≤ 1/10^21 := by
  exact (tailRows_norm _ (pole_tail (order j.2) j.1).1).trans_le
    ((pole_tail _ _).2.trans e₀_bound.le)

theorem Ccol_norm {σ : ℝ} (hσ : |σ| = 1) (j : FinIndex) : ‖Ccol σ hσ j‖ ≤ 5/10^19 := by
  rw [Ccol, tailRows_norm]
  exact (finite_to_tail hσ j).2

def B (σ : ℝ) : Coeff TailIndex →L[ℝ] Coeff FinIndex :=
  σ • fromColumns Bcol Bcol_norm

def E (σ : ℝ) : Coeff TailIndex →L[ℝ] Coeff TailIndex :=
  σ • fromColumns Ecol Ecol_norm

def C (σ : ℝ) (hσ : |σ| = 1) : Coeff FinIndex →L[ℝ] Coeff TailIndex :=
  fromColumns (Ccol σ hσ) (Ccol_norm hσ)

theorem B_norm {σ : ℝ} (hσ : |σ| = 1) : ‖B σ‖ ≤ 68000 := by
  rw [B, norm_smul, Real.norm_eq_abs, hσ, one_mul]
  exact columns_norm (by norm_num) Bcol_norm

theorem E_norm {σ : ℝ} (hσ : |σ| = 1) : ‖E σ‖ ≤ 1/10^21 := by
  rw [E, norm_smul, Real.norm_eq_abs, hσ, one_mul]
  exact columns_norm (by norm_num) Ecol_norm

theorem C_norm {σ : ℝ} (hσ : |σ| = 1) : ‖C σ hσ‖ ≤ 5/10^19 :=
  columns_norm (by norm_num) (Ccol_norm hσ)

theorem M_action (σ : ℝ) (x : Coeff FinIndex) (i : FinIndex) :
    HasSum (fun j : FinIndex => coordinate (column σ j.1 j.2) i.1 i.2 * x j)
      (M σ x i) := by
  rw [M_apply]
  exact hasSum_fintype _

theorem C_action {σ : ℝ} (hσ : |σ| = 1) (x : Coeff FinIndex) (i : TailIndex) :
    HasSum (fun j : FinIndex => coordinate (column σ j.1 j.2) i.1 i.2 * x j)
      (C σ hσ x i) :=
  columns_apply (Ccol_norm hσ) x i

private theorem project_smul (σ : ℝ) (x : ℝ × ℝ) (b : Bool) :
    project (σ • x) b = σ * project x b := by cases b <;> rfl

private theorem project_add (x y : ℝ × ℝ) (b : Bool) :
    project (x + y) b = project x b + project y b := by cases b <;> rfl

theorem B_action (σ : ℝ) (x : Coeff TailIndex) (i : FinIndex) :
    HasSum (fun j : TailIndex => coordinate (column σ j.1 j.2) i.1 i.2 * x j)
      (B σ x i) := by
  have h := (columns_apply Bcol_norm x i).mul_left σ
  apply h.congr_fun
  intro j
  rw [coordinate, noncore_jet σ j.1 j.2 j.1.property.1 (tail_not_core j.1) (finite_node i.1),
    ite_eq_right (finite_ne_tail i.1 j.1), zero_add, project_smul, mul_assoc]
  rfl

private theorem tail_entry (σ : ℝ) (i j : TailIndex) :
    coordinate (column σ j.1 j.2) i.1 i.2 =
      (if j = i then 1 else 0) + σ * Ecol j i := by
  rw [coordinate, noncore_jet σ j.1 j.2 j.1.property.1 (tail_not_core j.1) i.1.property.1,
    project_add, project_smul]
  refine congrArg₂ (· + ·) ?_ rfl
  rcases i with ⟨m,b⟩
  rcases j with ⟨n,c⟩
  by_cases h : m = n
  · subst m
    cases b <;> cases c <;> simp [project, order, Order.unit]
  · have hn : m.val ≠ n.val := fun he => h (Subtype.ext he)
    simp [hn,Ne.symm h, project]

theorem E_action (σ : ℝ) (x : Coeff TailIndex) (i : TailIndex) :
    HasSum (fun j : TailIndex => coordinate (column σ j.1 j.2) i.1 i.2 * x j)
      ((x + E σ x) i) := by
  have h := (hasSum_ite_eq i (x i)).add ((columns_apply Ecol_norm x i).mul_left σ)
  apply h.congr_fun
  intro j
  rw [tail_entry, add_mul, mul_assoc]
  by_cases hji : j = i
  · subst j; simp
  · simp [hji]

end Interpolation
end
end TriangularVortexLattices.ExactCertificates
