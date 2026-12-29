import ExactCertificates.PeriodicTail

/-!
# Periodic interpolation jets, including later aliases

A periodic column centered at n contributes precisely on the nodes m
congruent to n modulo 36. The exponential at an alias still has rate
π(H−h), even when m no longer belongs to the core.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real
namespace Pole

private def sineOffset (n : ℤ) (t : ℝ) := sin (κ*(t-n))
private def cosSlope (n : ℤ) (t : ℝ) := κ*cos (κ*(t-n))
private def sineSquare (n : ℤ) := sineOffset n * sineOffset n

private theorem sine_smooth (n : ℤ) (k : ℕ) : ContDiff ℝ k (sineOffset n) := by
  unfold sineOffset
  fun_prop

private theorem cos_smooth (n : ℤ) (k : ℕ) : ContDiff ℝ k (cosSlope n) := by
  unfold cosSlope
  fun_prop

private theorem square_smooth (n : ℤ) (k : ℕ) : ContDiff ℝ k (sineSquare n) :=
  (sine_smooth _ _).mul (sine_smooth _ _)

private theorem sine_deriv (n : ℤ) : deriv (sineOffset n) = cosSlope n := by
  funext t
  have h := (((hasDerivAt_id' t).sub_const (n:ℝ)).const_mul κ).sin
  unfold sineOffset cosSlope
  simpa only [mul_one, mul_comm] using h.deriv

private theorem cos_deriv (n : ℤ) (t : ℝ) : deriv (cosSlope n) t = -κ^2 * sineOffset n t := by
  have h := ((((hasDerivAt_id' t).sub_const (n:ℝ)).const_mul κ).cos.const_mul κ).deriv
  unfold cosSlope
  rw [h, sineOffset]
  ring

private theorem sine_zero (m n : ℤ) : sineOffset n m = 0 ↔ m%36 = n%36 := by
  rw [sineOffset, sin_eq_zero_iff, κ]
  have hp := Real.pi_ne_zero
  constructor
  · rintro ⟨k,hk⟩
    have he : m-n = 36*k := by
      have h : (m:ℝ)-n = 36*k := by
        apply mul_right_cancel₀ hp
        linear_combination -36*hk
      exact_mod_cast h
    omega
  · intro he
    refine ⟨(m-n)/36,?_⟩
    have hk : (m:ℝ)-n = 36*((((m-n)/36:ℤ)):ℝ) :=
      by exact_mod_cast (show m-n = 36*((m-n)/36) by omega)
    rw [hk]
    ring

private theorem slope_square {m n : ℤ} (h : sineOffset n m = 0) : cosSlope n m ^ 2 = κ^2 := by
  unfold cosSlope
  rw [mul_pow]
  unfold sineOffset at h
  have he := sin_sq_add_cos_sq (κ*((m:ℝ)-n))
  rw [h, zero_pow (by decide : 2 ≠ 0), zero_add] at he
  rw [he, mul_one]

private theorem square_jets {m n : ℤ} (h : sineOffset n m = 0) :
    sineSquare n m = 0 ∧ deriv (sineSquare n) m = 0 ∧
    iteratedDeriv 2 (sineSquare n) m = 2 * κ^2 ∧ iteratedDeriv 3 (sineSquare n) m = 0 := by
  have h₂ : iteratedDeriv 2 (sineOffset n) m = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, sine_deriv, cos_deriv, h, mul_zero]
  have hs := slope_square h
  rw [← iteratedDeriv_one]
  unfold sineSquare
  refine ⟨by simp [h], ?_, ?_, ?_⟩
  all_goals
    rw [iteratedDeriv_mul (sine_smooth _ _).contDiffAt (sine_smooth _ _).contDiffAt]
    norm_num [Finset.sum_range_succ, Nat.choose, h, h₂, sine_deriv]
  linear_combination 2*hs

private theorem simple_eq {n : ℤ} (hn : n % 36 ∈ residues) :
    (simpleExpansion n).value * sineOffset n = periodicProduct * cosSlope n :=
  funext (simple_identity hn)

private theorem double_eq {n : ℤ} (hn : n % 36 ∈ residues) :
    (doubleExpansion n).value * sineSquare n = periodicProduct * (fun _ => κ^2) := by
  funext t
  simpa only [Pi.mul_apply, sineSquare, sineOffset, sq] using double_identity hn t

private theorem simple_jets {m n : ℤ} (hn : n % 36 ∈ residues) (hm : m%36 ∈ residues)
    (ha : m%36 = n%36) :
    (simpleExpansion n).value m = 0 ∧ deriv (simpleExpansion n).value m = nodeQ (m%36) := by
  have hs := (sine_zero m n).mpr ha
  have hc : cosSlope n m ≠ 0 := by
    intro he
    have h := slope_square hs
    rw [he, zero_pow (by decide : 2 ≠ 0)] at h
    exact (pow_pos κ_pos 2).ne h
  obtain ⟨hv,hd,hq,_⟩ := periodicProduct_jets hm
  have h₁ := congrArg (fun f : ℝ → ℝ => iteratedDeriv 1 f m) (simple_eq hn)
  have h₂ := congrArg (fun f : ℝ → ℝ => iteratedDeriv 2 f m) (simple_eq hn)
  have eqV : (simpleExpansion n).value m = 0 := by
    rw [iteratedDeriv_mul ((simpleExpansion n).value_smooth _).contDiffAt
      (sine_smooth _ _).contDiffAt, iteratedDeriv_mul (periodicProduct_smooth _).contDiffAt
      (cos_smooth _ _).contDiffAt] at h₁
    norm_num [Finset.sum_range_succ, Nat.choose, hs, hv, hd, sine_deriv] at h₁
    exact h₁.resolve_right hc
  refine ⟨eqV, ?_⟩
  rw [iteratedDeriv_mul ((simpleExpansion n).value_smooth _).contDiffAt
    (sine_smooth _ _).contDiffAt, iteratedDeriv_mul (periodicProduct_smooth _).contDiffAt
    (cos_smooth _ _).contDiffAt] at h₂
  norm_num [Finset.sum_range_succ, Nat.choose, hs, hv, hd, sine_deriv, eqV] at h₂
  linarith only [h₂.resolve_right hc,hq]

private theorem double_jets {m n : ℤ} (hn : n % 36 ∈ residues) (hm : m%36 ∈ residues)
    (ha : m%36 = n%36) :
    (doubleExpansion n).value m = nodeQ (m%36) ∧
      deriv (doubleExpansion n).value m = iteratedDeriv 3 periodicProduct m / 6 := by
  obtain ⟨hv,hd,hq,_⟩ := periodicProduct_jets hm
  obtain ⟨hs,hs₁,hs₂,hs₃⟩ := square_jets ((sine_zero m n).mpr ha)
  have h₂ := congrArg (fun f : ℝ → ℝ => iteratedDeriv 2 f m) (double_eq hn)
  have h₃ := congrArg (fun f : ℝ → ℝ => iteratedDeriv 3 f m) (double_eq hn)
  have hc (k : ℕ) : ContDiff ℝ k (fun _ : ℝ => κ^2) := contDiff_const
  have hp : κ^2 ≠ 0 := (pow_pos κ_pos 2).ne'
  constructor
  · rw [iteratedDeriv_mul ((doubleExpansion n).value_smooth _).contDiffAt
      (square_smooth _ _).contDiffAt, iteratedDeriv_mul (periodicProduct_smooth _).contDiffAt
      (hc _).contDiffAt] at h₂
    norm_num [Finset.sum_range_succ, Nat.choose, hv, hd, hs, hs₁, hs₂] at h₂
    apply mul_right_cancel₀ hp
    linear_combination h₂/2 + κ^2 * hq
  · rw [iteratedDeriv_mul ((doubleExpansion n).value_smooth _).contDiffAt
      (square_smooth _ _).contDiffAt, iteratedDeriv_mul (periodicProduct_smooth _).contDiffAt
      (hc _).contDiffAt] at h₃
    norm_num [Finset.sum_range_succ, Nat.choose, hv, hd, hs, hs₁, hs₂, hs₃] at h₃
    apply mul_right_cancel₀ hp
    linear_combination h₃/6

def periodicRaw : Order → ℤ → ℝ → ℝ
  | .simple, n => (simpleExpansion n).value
  | .double, n => (doubleExpansion n).value

theorem periodicRaw_smooth (j : Order) (n : ℤ) (k : ℕ) : ContDiff ℝ k (periodicRaw j n) := by
  cases j
  · exact (simpleExpansion n).value_smooth _
  · exact (doubleExpansion n).value_smooth _

private theorem zero_of_product {m : ℤ} (hm : m%36 ∈ residues) {f g u : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hu : Differentiable ℝ u)
    (he : f * g = periodicProduct * u) (hne : g m ≠ 0) :
    f m = 0 ∧ deriv f m = 0 := by
  obtain ⟨hv,hd,_⟩ := periodicProduct_jets hm
  have h₀ := congrFun he (m:ℝ)
  rw [Pi.mul_apply, Pi.mul_apply, hv, zero_mul] at h₀
  have h := (mul_eq_zero.mp h₀).resolve_right hne
  have h₁ := congrArg (fun F : ℝ → ℝ => deriv F m) he
  rw [deriv_mul (hf _) (hg _), deriv_mul
    ((periodicProduct_smooth 1).differentiable (by simp) _) (hu _), hv, hd, h, zero_mul,
    zero_mul, zero_mul, add_zero, add_zero] at h₁
  exact ⟨h,(mul_eq_zero.mp h₁).resolve_right hne⟩

private theorem periodic_off (j : Order) {m n : ℤ} (hn : n%36 ∈ residues) (hm : m%36 ∈ residues)
    (ha : m%36 ≠ n%36) : periodicRaw j n m = 0 ∧ deriv (periodicRaw j n) m = 0 := by
  have hne := (sine_zero m n).not.mpr ha
  cases j
  · exact zero_of_product hm ((periodicRaw_smooth .simple n 1).differentiable (by simp))
      ((sine_smooth n 1).differentiable (by simp)) ((cos_smooth n 1).differentiable (by simp))
      (simple_eq hn) hne
  · exact zero_of_product hm ((periodicRaw_smooth .double n 1).differentiable (by simp))
      ((square_smooth n 1).differentiable (by simp)) (differentiable_const _)
      (double_eq hn) (mul_ne_zero hne hne)

def coreRate₀ : ℝ := π*(H-Spectrum.h)

theorem periodicDirect_eq (j : Order) (n : ℤ) :
    periodicDirect j n = fun t => exp (-coreRate₀*t) * periodicRaw j n t := by
  funext t
  rw [coreRate₀, ← neg_mul]
  cases j
  · exact (simpleExpansion n).direct_eq t
  · exact (doubleExpansion n).direct_eq t

theorem periodicDirect_deriv (j : Order) (n : ℤ) (t : ℝ) :
    deriv (periodicDirect j n) t = exp (-coreRate₀*t) *
      (deriv (periodicRaw j n) t - coreRate₀*periodicRaw j n t) := by
  have hd := ((periodicRaw_smooth j n 1).differentiable (by simp) t).hasDerivAt
  have he := ((((hasDerivAt_id' t).const_mul (-coreRate₀)).exp).mul hd).deriv
  rw [periodicDirect_eq]
  change deriv ((fun x => exp (-coreRate₀*x)) * periodicRaw j n) t = _
  rw [he]
  ring

/-- The alias entries of the direct periodic block. -/
def aliasJet (j : Order) (m : ℤ) : ℝ × ℝ :=
  let a := jetRate m - coreRate₀
  match j with
  | .simple => (0, exp (a*m))
  | .double => (exp (a*m), exp (a*m) * a)

theorem periodic_jet (j : Order) {m n : ℤ} (hn : n%36 ∈ residues) (hm : m%36 ∈ residues) :
    profileJet (periodicDirect j n) m =
      if m%36 = n%36 then aliasJet j m else 0 := by
  rw [profileJet, periodicDirect_deriv, periodicDirect_eq]
  by_cases ha : m%36 = n%36
  · have hq : nodeQ (m%36) ≠ 0 :=
      ne_of_gt ((by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hm))
    have he : exp ((jetRate m-coreRate₀)*m) = exp (jetRate m*m)*exp (-coreRate₀*m) := by
      rw [← exp_add]; congr 1; ring
    cases j with
    | simple =>
      obtain ⟨hv,hd⟩ := simple_jets hn hm ha
      simp only [ite_eq_left ha, periodicRaw, hv, hd, nodeJet, aliasJet, he]
      apply Prod.ext <;> dsimp only <;> field_simp <;> ring
    | double =>
      obtain ⟨hv,hd⟩ := double_jets hn hm ha
      simp only [ite_eq_left ha, periodicRaw, hv, hd, nodeJet, jetShift, aliasJet, he]
      apply Prod.ext <;> dsimp only <;> field_simp
      ring
  · obtain ⟨hv,hd⟩ := periodic_off j hn hm ha
    simp [ha, hv, hd, nodeJet]

theorem periodic_jet_self (j : Order) {n : ℤ} (hn : n ∈ coreNodes) :
    profileJet (periodicDirect j n) n = j.unit := by
  have hr : n%36 ∈ residues :=
    (by decide +kernel : ∀ m ∈ coreNodes, m%36 ∈ residues) n hn
  rw [periodic_jet j hr hr]
  cases j <;> simp [jetRate, hn, aliasJet, coreRate₀, H, Spectrum.h, Order.unit]

end Pole
end
end TriangularVortexLattices.ExactCertificates
