module

public import ExactCertificates.JetBounds
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases

/-!
# Bounds for the first three Taylor coefficients on the far ray

The product estimate uses the Leibniz rule. The denominator of the
rational profiles is at least one here. This controls its reciprocal
and the first two derivatives separately.
-/

@[expose] public section
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real Filter
open scoped Topology
namespace Far

structure Jet (f : ℝ → ℝ) (t M : ℝ) : Prop where
  smooth : ContDiffAt ℝ 2 f t
  bound : ∀ k : ℕ, k ≤ 2 → |iteratedDeriv k f t| ≤ M

namespace Jet
variable {f g : ℝ → ℝ} {M N t : ℝ}

theorem nonneg (hf : Jet f t M) : 0 ≤ M := (abs_nonneg _).trans (hf.bound 0 (by decide))

theorem mono (hf : Jet f t M) (h : M ≤ N) : Jet f t N :=
  ⟨hf.smooth,fun k hk => (hf.bound k hk).trans h⟩

theorem diff (hf : Jet f t M) {k : ℕ} (hk : k ≤ 2) : ContDiffAt ℝ k f t :=
  hf.smooth.of_le (by exact_mod_cast hk)

theorem constant (c t : ℝ) : Jet (fun _ => c) t |c| := by
  refine ⟨contDiffAt_const,fun k _ => ?_⟩
  rw [iteratedDeriv_const]
  split <;> simp

theorem linear (ht : 1 ≤ t) : Jet (fun x => x) t t := by
  refine ⟨contDiffAt_id,fun k _ => ?_⟩
  change |iteratedDeriv k id t| ≤ t
  rw [iteratedDeriv_id]
  split_ifs <;> simp [abs_of_nonneg (zero_le_one.trans ht),ht,zero_le_one.trans ht]

theorem scale (hf : Jet f t M) (a : ℝ) : Jet (fun x => a*f x) t (|a| * M) := by
  refine ⟨contDiffAt_const.mul hf.smooth,fun k hk => ?_⟩
  rw [iteratedDeriv_const_mul_field,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf.bound k hk) (abs_nonneg _)

theorem add (hf : Jet f t M) (hg : Jet g t N) :
    Jet (fun x => f x + g x) t (M+N) := by
  refine ⟨hf.smooth.add hg.smooth,fun k hk => ?_⟩
  change |iteratedDeriv k (f+g) t| ≤ _
  rw [iteratedDeriv_add (hf.diff hk) (hg.diff hk)]
  exact (abs_add_le _ _).trans (add_le_add (hf.bound k hk) (hg.bound k hk))

theorem sub (hf : Jet f t M) (hg : Jet g t N) :
    Jet (fun x => f x - g x) t (M+N) := by
  refine ⟨hf.smooth.sub hg.smooth,fun k hk => ?_⟩
  change |iteratedDeriv k (f-g) t| ≤ _
  rw [iteratedDeriv_sub (hf.diff hk) (hg.diff hk)]
  exact (abs_sub _ _).trans (add_le_add (hf.bound k hk) (hg.bound k hk))

theorem mul (hf : Jet f t M) (hg : Jet g t N) :
    Jet (fun x => f x * g x) t (4*M*N) := by
  refine ⟨hf.smooth.mul hg.smooth,fun k hk => ?_⟩
  change |iteratedDeriv k (f*g) t| ≤ _
  rw [iteratedDeriv_mul (hf.diff hk) (hg.diff hk)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ)*M*N) (Finset.sum_le_sum ?_) ?_)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [abs_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound j (by omega)) (by positivity))
      (hg.bound _ (by omega)) (abs_nonneg _) (mul_nonneg (by positivity) hf.nonneg)
  · rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show (2:ℕ)^k ≤ 4 by interval_cases k <;> decide)) hf.nonneg) hg.nonneg

theorem pow (hf : Jet f t M) (j : ℕ) : Jet (fun x => f x ^ j) t ((4*M)^j) := by
  induction j with
  | zero => simpa using constant 1 t
  | succ j ih =>
    simp_rw [pow_succ']
    exact hf.mul ih

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ} {C : ι → ℝ}
    (hf : ∀ i ∈ s, Jet (F i) t (C i)) :
    Jet (fun x => ∑ i ∈ s, F i x) t (∑ i ∈ s, C i) := by
  refine ⟨ContDiffAt.sum (fun i hi => (hf i hi).smooth),fun k hk => ?_⟩
  rw [iteratedDeriv_fun_sum (fun i hi => (hf i hi).diff hk)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (hf i hi).bound k hk)

theorem damped {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 25) (t : ℝ) :
    Jet (fun x => exp (-d*x)) t (625*exp (-d*t)) := by
  refine ⟨by fun_prop,fun k hk => ?_⟩
  rw [iteratedDeriv_exp_const_mul,abs_mul,abs_pow,abs_neg,abs_of_nonneg hd,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hd hd' k).trans
    (by interval_cases k <;> norm_num)) (exp_pos _).le

end Jet

private theorem inverse_deriv {s t : ℝ} (ht : D s t ≠ 0) :
    deriv (fun x => (D s x)⁻¹) t = -(1-s) / (D s t)^2 := by
  have hd : HasDerivAt (D s) (1-s) t := by
    unfold D
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (1-s)).const_add s
  exact (hd.inv ht).deriv

theorem inverse_jet {s t : ℝ} (h : 0 ≤ s) (h' : s ≤ 1) (ht : 1 ≤ t) :
    Jet (fun x => (D s x)⁻¹) t 2 := by
  have hl : 1 ≤ D s t := by unfold D; nlinarith
  have hp : 0 < D s t := one_pos.trans_le hl
  have hd : HasDerivAt (D s) (1-s) t := by
    unfold D
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (1-s)).const_add s
  have he : deriv (fun x => (D s x)⁻¹) =ᶠ[𝓝 t] fun x => -(1-s) / (D s x)^2 :=
    (hd.continuousAt.eventually_ne hp.ne').mono (fun _ hs => inverse_deriv hs)
  refine ⟨(show ContDiffAt ℝ 2 (D s) t by unfold D; fun_prop).inv hp.ne',fun k hk => ?_⟩
  interval_cases k
  · rw [iteratedDeriv_zero,abs_of_pos (inv_pos.mpr hp),← one_div]
    exact (div_le_self one_pos.le hl).trans (by norm_num)
  · rw [iteratedDeriv_one,inverse_deriv hp.ne',abs_div,abs_neg,abs_of_nonneg (by linarith : 0 ≤ 1-s),
      abs_of_pos (by positivity : 0 < D s t ^ 2)]
    exact (div_le_self (by linarith) (one_le_pow₀ hl)).trans (by linarith)
  · rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
    change |deriv ((fun _ => -(1-s)) / D s ^ 2) t| ≤ 2
    rw [((hasDerivAt_const t (-(1-s))).div (hd.pow 2) (pow_ne_zero _ hp.ne')).deriv]
    simp only [Pi.pow_apply,Nat.cast_ofNat,zero_mul,zero_sub,neg_mul,neg_neg,show (2:ℕ)-1=1 from rfl,pow_one]
    have hq : (1-s)^2 ≤ 1 := by nlinarith
    rw [show (1-s)*(2 * D s t * (1-s)) / (D s t ^ 2)^2 = 2*(1-s)^2 / D s t^3 by
      field_simp,abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (one_le_pow₀ hl)).trans (by linarith)

end Far
end
end TriangularVortexLattices.ExactCertificates
