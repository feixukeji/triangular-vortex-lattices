import ExactCertificates.PoleMoments
import ExactCertificates.JetBounds

/-!
# Values of the direct nonperiodic interpolation columns

Differentiating the cleared identities avoids taking a quotient at a
removable singularity. At a noncore node the resulting coordinates
are precisely the corresponding unit vectors of the interpolation matrix.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section

namespace Pole

def Order.degree : Order → ℕ
  | .simple => 1
  | .double => 2

def Order.unit : Order → ℝ × ℝ
  | .simple => (0,1)
  | .double => (1,0)

private def offsetPower (n : ℤ) (m : ℕ) (t : ℝ) := (t-n)^m

private theorem offset_deriv (n : ℤ) (m k : ℕ) :
    iteratedDeriv k (offsetPower n m) n = if k = m then (m.factorial:ℝ) else 0 := by
  have h := congrFun (iteratedDeriv_comp_sub_const k (· ^ m) (n:ℝ)) n
  simp only [sub_self, iteratedDeriv_fun_pow_zero] at h
  simp only [apply_ite Nat.cast, Nat.cast_zero] at h
  exact h

private theorem offset_smooth (n : ℤ) (m k : ℕ) : ContDiff ℝ k (offsetPower n m) := by
  unfold offsetPower
  fun_prop

private theorem cleared_pole (j : Order) {n : ℤ} (hn : n % 36 ∈ residues) :
    periodicProduct = poleColumn j n * offsetPower n j.degree := by
  funext t
  cases j with
  | simple => simpa only [Pi.mul_apply, Order.degree, offsetPower, pow_one] using (pole_simple hn t).symm
  | double => exact (pole_double hn t).symm

private theorem pole_center (j : Order) {n : ℤ} (hn : n % 36 ∈ residues) (k : ℕ) :
    iteratedDeriv k periodicProduct n =
      ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ) * iteratedDeriv i (poleColumn j n) n *
        (if k-i = j.degree then (j.degree.factorial:ℝ) else 0) := by
  rw [cleared_pole j hn, iteratedDeriv_mul (poleColumn_smooth _ _ _).contDiffAt
    (offset_smooth _ _ _).contDiffAt]
  simp_rw [offset_deriv]

theorem simple_center {n : ℤ} (hn : n % 36 ∈ residues) :
    poleColumn .simple n n = 0 ∧ deriv (poleColumn .simple n) n = nodeQ (n%36) := by
  have h₁ := pole_center .simple hn 1
  have h₂ := pole_center .simple hn 2
  norm_num [Order.degree, Finset.sum_range_succ, Nat.choose, (periodicProduct_jets hn).2.1] at h₁ h₂
  exact ⟨h₁.symm, by linarith only [h₂, (periodicProduct_jets hn).2.2.1]⟩

theorem double_center {n : ℤ} (hn : n % 36 ∈ residues) :
    poleColumn .double n n = nodeQ (n%36) ∧
      deriv (poleColumn .double n) n = iteratedDeriv 3 periodicProduct n / 6 := by
  have h₂ := pole_center .double hn 2
  have h₃ := pole_center .double hn 3
  norm_num [Order.degree, Finset.sum_range_succ, Nat.choose, Nat.factorial] at h₂ h₃
  exact ⟨by linarith only [h₂, (periodicProduct_jets hn).2.2.1], by linarith only [h₃]⟩

theorem off_center (j : Order) {m n : ℤ} (hn : n % 36 ∈ residues)
    (hm : m % 36 ∈ residues) (hne : m ≠ n) :
    poleColumn j n m = 0 ∧ deriv (poleColumn j n) m = 0 := by
  have hu : offsetPower n j.degree m ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (by exact_mod_cast hne))
  obtain ⟨hv,hd,_⟩ := periodicProduct_jets hm
  rw [cleared_pole j hn, Pi.mul_apply] at hv
  have hv' := (mul_eq_zero.mp hv).resolve_right hu
  rw [cleared_pole j hn, deriv_mul
    ((poleColumn_smooth _ _ 1).differentiable (by simp) _)
    ((offset_smooth _ _ 1).differentiable (by simp) _), hv', zero_mul, add_zero] at hd
  exact ⟨hv', (mul_eq_zero.mp hd).resolve_right hu⟩

def profileJet (f : ℝ → ℝ) (m : ℤ) := nodeJet m (f m) (deriv f m)

theorem direct_jet (j : Order) {m n : ℤ} (hn : n % 36 ∈ residues)
    (hc : n ∉ coreNodes) (hm : m % 36 ∈ residues) :
    profileJet (poleColumn j n) m = if m = n then j.unit else 0 := by
  by_cases h : m = n
  · subst m
    have hq : nodeQ (n%36) ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hn))
    cases j with
    | simple =>
      simp [profileJet, nodeJet, jetRate, hc, (simple_center hn).1, (simple_center hn).2, Order.unit, hq]
    | double =>
      simp only [profileJet, nodeJet, jetShift, jetRate, ite_eq_right hc, (double_center hn).1,
        (double_center hn).2, zero_mul, Real.exp_zero, ite_true, Order.unit]
      apply Prod.ext <;> dsimp only
      · field_simp
      · field_simp
        ring
  · obtain ⟨hv,hd⟩ := off_center j hn hm h
    simp [profileJet, nodeJet, h, hv, hd]

end Pole
end
end TriangularVortexLattices.ExactCertificates
