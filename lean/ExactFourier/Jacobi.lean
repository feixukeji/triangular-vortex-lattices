module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The odd Jacobi product

This normalization omits the constant, nonzero Euler product. The linear
factors give an exact description of the zeros. Differentiating at the
origin and using the period laws will show that all vortices are simple.
-/

@[expose] public section

open Set Filter Complex
open scoped Real

namespace SQ.Jacobi

noncomputable section

/-- The product `(x;q)∞` for a fixed nome `q`. -/
def poch (q x : ℂ) : ℂ := ∏' n : ℕ, (1 - x * q ^ n)

variable {q τ : ℂ}

private lemma summable_terms (hq : ‖q‖ < 1) (x : ℂ) :
    Summable (fun n : ℕ => ‖-(x * q ^ n)‖) := by
  simpa only [norm_neg, norm_mul, norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left ‖x‖

lemma poch_split (hq : ‖q‖ < 1) (x : ℂ) :
    poch q x = (1 - x) * poch q (x * q) := by
  have h : Multipliable (fun n : ℕ => 1 - (x * q) * q ^ n) :=
    multipliable_one_add_of_summable (f := fun n : ℕ => -((x * q) * q ^ n))
      (summable_terms hq (x * q))
  have h' : Multipliable (fun n : ℕ => 1 - x * q ^ (n + 1)) := by
    simpa only [pow_succ', mul_assoc] using h
  simpa only [pow_zero, mul_one, pow_succ', mul_assoc, poch] using
    tprod_eq_zero_mul' (f := fun n : ℕ => 1 - x * q ^ n) h'

lemma poch_ne_zero (hq : ‖q‖ < 1) {x : ℂ} (hx : ∀ n : ℕ, x * q ^ n ≠ 1) :
    poch q x ≠ 0 := by
  exact tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(x * q ^ n))
    (fun n => sub_ne_zero.mpr (hx n).symm) (summable_terms hq x)

lemma poch_self_ne_zero (hq : ‖q‖ < 1) : poch q q ≠ 0 := by
  apply poch_ne_zero hq
  intro n h
  have h₁ : ‖q * q ^ n‖ < 1 := by
    rw [← pow_succ', norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
  simp [h] at h₁

lemma differentiable_poch (hq : ‖q‖ < 1) : Differentiable ℂ (poch q) := by
  have hp : HasProdLocallyUniformlyOn (fun (n : ℕ) (x : ℂ) => 1 - x * q ^ n) (poch q) univ := by
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
    intro K _ hK
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_id (s := K))
    refine Summable.hasProdUniformlyOn_nat_one_add (f := fun n x => -(x * q ^ n))
      hK ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left C)
      (.of_forall fun n x hx => ?_) (fun _ => by fun_prop)
    simp only [norm_neg, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hC x hx) (by positivity)
  rw [← differentiableOn_univ]
  exact (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hp).differentiableOn
    (.of_forall fun _ => by simpa [Finset.prod_fn] using
      DifferentiableOn.finsetProd (fun _ _ => by fun_prop)) isOpen_univ

/-- The exponential covering with period one. -/
def e (z : ℂ) : ℂ := Complex.exp (2 * π * I * z)

lemma e_norm_lt_one (hτ : 0 < τ.im) : ‖e τ‖ < 1 := by
  rw [e, Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]
  have := Real.pi_pos
  nlinarith

lemma e_add (z w : ℂ) : e (z + w) = e z * e w := by
  rw [e, mul_add, Complex.exp_add]; rfl

lemma e_mul_neg (z : ℂ) : e z * e (-z) = 1 := by
  rw [← e_add, add_neg_cancel, e, mul_zero, Complex.exp_zero]

lemma e_one : e 1 = 1 := by rw [e, mul_one, Complex.exp_two_pi_mul_I]

lemma e_poch_zero {z : ℂ} (hτ : 0 < τ.im) (h : poch (e τ) (e z) = 0) :
    ∃ n : ℕ, ∃ m : ℤ, z + n * τ = m := by
  by_contra! hn
  refine poch_ne_zero (e_norm_lt_one hτ) (x := e z) (fun n he => ?_) h
  unfold e at he
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_one_iff] at he
  obtain ⟨m, hm⟩ := he
  apply hn n m
  apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
  linear_combination hm

/-- The odd theta function, with its nonzero constant factor suppressed. -/
def odd (τ z : ℂ) : ℂ :=
  Complex.exp (-(π * I * z)) * poch (e τ) (e z) * poch (e τ) (e (-z) * e τ)

lemma differentiable_odd (hτ : 0 < τ.im) : Differentiable ℂ (odd τ) := by
  have hd := differentiable_poch (e_norm_lt_one hτ)
  exact ((show Differentiable ℂ (fun z : ℂ => Complex.exp (-(π * I * z))) by fun_prop).mul
    (hd.comp (show Differentiable ℂ e by unfold e; fun_prop))).mul
    (hd.comp (show Differentiable ℂ (fun z : ℂ => e (-z) * e τ) by unfold e; fun_prop))

lemma odd_zero (hτ : 0 < τ.im) : odd τ 0 = 0 := by
  have h₀ : e 0 = 1 := by simp [e]
  rw [odd, poch_split (e_norm_lt_one hτ) (e 0), h₀, sub_self]
  ring

lemma odd_zero_mem {z : ℂ} (hτ : 0 < τ.im) (h : odd τ z = 0) :
    ∃ m n : ℤ, z = m + n * τ := by
  unfold odd at h
  rcases mul_eq_zero.mp h with h | h
  · obtain ⟨n, m, hm⟩ := e_poch_zero hτ ((mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _))
    refine ⟨m, -(n : ℤ), ?_⟩
    push_cast
    linear_combination hm
  · rw [← e_add] at h
    obtain ⟨n, m, hm⟩ := e_poch_zero hτ h
    refine ⟨-m, (n : ℤ) + 1, ?_⟩
    push_cast
    linear_combination -hm

lemma odd_sub_one (τ z : ℂ) : odd τ (z - 1) = -odd τ z := by
  have h : e (z - 1) = e z := by simpa [e_one] using (e_add (z - 1) 1).symm
  have h' : e (-(z - 1)) = e (-z) := by rw [neg_sub, sub_eq_neg_add, e_add, e_one, mul_one]
  rw [odd, h, h', odd, show -(π * I * (z - 1)) = -(π * I * z) + π * I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

lemma odd_add_tau (hτ : 0 < τ.im) (z : ℂ) :
    odd τ (z + τ) = -Complex.exp (-(π * I * (τ + 2 * z))) * odd τ z := by
  have h : e (-(z + τ)) * e τ = e (-z) := by
    rw [← e_add, show -(z + τ) + τ = -z by ring]
  have h' : Complex.exp (-(π * I * (τ + 2 * z))) * Complex.exp (-(π * I * z)) =
      Complex.exp (-(π * I * (z + τ))) * e (-z) := by
    rw [e, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hq := e_norm_lt_one hτ
  rw [odd, h, e_add, odd, poch_split hq (e (-z)), poch_split hq (e z)]
  linear_combination
    (poch (e τ) (e z * e τ) * poch (e τ) (e (-z) * e τ) * (1 - e z)) * h' -
    (Complex.exp (-(π * I * (z + τ))) * poch (e τ) (e z * e τ) *
      poch (e τ) (e (-z) * e τ)) * e_mul_neg z

lemma odd_sub_tau (hτ : 0 < τ.im) (z : ℂ) :
    odd τ (z - τ) = -Complex.exp (π * I * (2 * z - τ)) * odd τ z := by
  have h := odd_add_tau hτ (z - τ)
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, neg_mul_neg, ← Complex.exp_add,
    show π * I * (2 * z - τ) + -(π * I * (τ + 2 * (z - τ))) = 0 by ring,
    Complex.exp_zero, one_mul]

lemma deriv_odd_zero_ne (hτ : 0 < τ.im) : deriv (odd τ) 0 ≠ 0 := by
  have hq := e_norm_lt_one hτ
  let g (z : ℂ) := Complex.exp (-(π * I * z)) * poch (e τ) (e z * e τ) *
    poch (e τ) (e (-z) * e τ)
  have hg : Differentiable ℂ g := by
    have hd := differentiable_poch hq
    exact ((show Differentiable ℂ (fun z : ℂ => Complex.exp (-(π * I * z))) by fun_prop).mul
      (hd.comp (show Differentiable ℂ (fun z : ℂ => e z * e τ) by unfold e; fun_prop))).mul
      (hd.comp (show Differentiable ℂ (fun z : ℂ => e (-z) * e τ) by unfold e; fun_prop))
  have h₀ : e 0 = 1 := by simp [e]
  have hg₀ : g 0 ≠ 0 := by simp [g, h₀, poch_self_ne_zero hq]
  have he : HasDerivAt e (2 * π * I) 0 := by
    simpa [e] using! ((hasDerivAt_id' (0 : ℂ)).const_mul (2 * π * I)).cexp
  have hd := (he.const_sub 1).mul (hg 0).hasDerivAt
  have hf : odd τ = (fun z => 1 - e z) * g := by
    funext z
    rw [odd, Pi.mul_apply, poch_split hq (e z)]
    unfold g
    ring
  rw [hf, hd.deriv, h₀, sub_self, zero_mul, add_zero]
  exact mul_ne_zero (neg_ne_zero.mpr Complex.two_pi_I_ne_zero) hg₀

end
end SQ.Jacobi
