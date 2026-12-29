import ExactFourier.Hirota

/-!
# Taylor coefficients at a zero of a Hirota solution

A nontrivial solution has only simple zeros. At such a zero all Taylor
coefficients follow from the first, second and seventh derivatives.
-/

open SQ
namespace Vortex.Hirota
noncomputable section

set_option maxHeartbeats 500000

variable {F G : ℂ → ℂ} {z : ℂ}

private def jetProduct (F : ℂ → ℂ) (z : ℂ) (a b n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), (n.choose i : ℂ) *
    iteratedDeriv (i+a) F z * iteratedDeriv (n-i+b) F z

private lemma jetProduct_eq (hd : Differentiable ℂ F) (z : ℂ) (a b n : ℕ) :
    iteratedDeriv n (fun x => iteratedDeriv a F x * iteratedDeriv b F x) z =
      jetProduct F z a b n := by
  have hc (j : ℕ) : ContDiff ℂ n (iteratedDeriv j F) :=
    (ContDiff.differentiable_iteratedDeriv' j hd.contDiff).contDiff
  rw [iteratedDeriv_fun_mul (hc a).contDiffAt (hc b).contDiffAt]
  have he (i j : ℕ) : iteratedDeriv i (iteratedDeriv j F) = iteratedDeriv (i+j) F := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  simp only [jetProduct,he]

private lemma jetEquation (h : Hirota F) (hd : Differentiable ℂ F) (z : ℂ) (n : ℕ) :
    jetProduct F z 0 4 n - 4 * jetProduct F z 1 3 n + 3 * jetProduct F z 2 2 n = 0 := by
  let P (a b : ℕ) (x : ℂ) := iteratedDeriv a F x * iteratedDeriv b F x
  have he : (fun x => P 0 4 x - 4 * P 1 3 x + 3 * P 2 2 x) = fun _ => 0 := by
    funext x
    simp only [P,iteratedDeriv_zero,← mul_assoc]
    exact h x
  have hc (j : ℕ) : ContDiff ℂ n (iteratedDeriv j F) :=
    (ContDiff.differentiable_iteratedDeriv' j hd.contDiff).contDiff
  have hp (a b : ℕ) : ContDiff ℂ n (P a b) := (hc a).mul (hc b)
  have hp₁ : ContDiff ℂ n (fun x => 4 * P 1 3 x) := contDiff_const.mul (hp 1 3)
  have hp₂ : ContDiff ℂ n (fun x => 3 * P 2 2 x) := contDiff_const.mul (hp 2 2)
  have hh := congrArg (fun f : ℂ → ℂ => iteratedDeriv n f z) he
  rw [iteratedDeriv_fun_add ((hp 0 4).sub hp₁).contDiffAt hp₂.contDiffAt,
    iteratedDeriv_fun_sub (hp 0 4).contDiffAt hp₁.contDiffAt,
    iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,
    iteratedDeriv_const, ite_self] at hh
  simpa only [P,jetProduct_eq hd] using hh

private lemma jetProduct_leading {k a b i : ℕ}
    (hz : ∀ j < k+2, iteratedDeriv j F z = 0) (hi : i+a = k+2) (hab : a+b = 4) :
    jetProduct F z a b (2*k) =
      ((2*k).choose i : ℂ) * iteratedDeriv (k+2) F z * iteratedDeriv (k+2) F z := by
  unfold jetProduct
  rw [Finset.sum_eq_single i]
  · by_cases hn : i ≤ 2*k
    · rw [hi,show 2*k-i+b=k+2 by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega : 2*k < i)]
      simp
  · intro j hj hji
    rw [Finset.mem_range] at hj
    by_cases h : j < i
    · rw [hz (j+a) (by omega), mul_zero, zero_mul]
    · rw [hz (2*k-j+b) (by omega), mul_zero]
  · intro hn
    rw [Finset.mem_range] at hn
    rw [Nat.choose_eq_zero_of_lt (by omega : 2*k < i)]
    simp

private lemma centralCoeff (k : ℕ) :
    (((2*k).choose (k+2) : ℂ) - 4 * (2*k).choose (k+1) + 3 * (2*k).choose k) ≠ 0 := by
  by_cases hk : k = 0
  · norm_num [hk, Nat.choose]
  have hy : ((2*k).choose (k+1) : ℂ) * (k+1) = ((2*k).choose k : ℂ) * k := by
    have hh := Nat.choose_succ_right_eq (2*k) k
    rw [show 2*k-k=k by omega] at hh
    exact_mod_cast hh
  have hz : ((2*k).choose (k+2) : ℂ) * (k+2) = ((2*k).choose (k+1) : ℂ) * (k-1 : ℂ) := by
    have hh := Nat.choose_succ_right_eq (2*k) (k+1)
    rw [show 2*k-(k+1)=k-1 by omega] at hh
    rw [show (k:ℂ)-1 = ((k-1 : ℕ) : ℂ) by rw [Nat.cast_sub (by omega),Nat.cast_one]]
    exact_mod_cast hh
  have hn : (6 : ℂ) * ((2*k).choose k : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  intro he
  apply hn
  linear_combination ((k : ℂ) + 1) * ((k : ℂ) + 2) * he - ((k : ℂ) + 1) * hz +
    (3 * (k : ℂ) + 9) * hy

theorem simple (h : Hirota F) (hd : Differentiable ℂ F) (hn : F ≠ 0) (hz : F z = 0) :
    iteratedDeriv 1 F z ≠ 0 := by
  classical
  have hex : ∃ m, iteratedDeriv m F z ≠ 0 := by
    by_contra! hu
    apply hn
    funext w
    rw [← Complex.taylorSeries_eq_of_entire hd z w]
    simp [hu]
  let m := Nat.find hex
  have hm : iteratedDeriv m F z ≠ 0 := Nat.find_spec hex
  have hmin (j : ℕ) (hj : j < m) : iteratedDeriv j F z = 0 :=
    not_not.mp (Nat.find_min hex hj)
  intro h₁
  have h₂ : 2 ≤ m := by
    by_contra! hlt
    interval_cases m
    · simp [hz] at hm
    · exact hm h₁
  obtain ⟨k,hk⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  rw [hk] at hm hmin
  have he := jetEquation h hd z (2*k)
  rw [jetProduct_leading (i := k+2) hmin (by omega) rfl,
      jetProduct_leading (i := k+1) hmin (by omega) rfl,
      jetProduct_leading (i := k) hmin (by omega) rfl] at he
  apply mul_ne_zero (mul_ne_zero (centralCoeff k) hm) hm
  linear_combination he

private lemma jetProduct_diff₀ {n : ℕ} (hf : F z = 0) (hg : G z = 0)
    (h : ∀ i < n+3, iteratedDeriv i F z = iteratedDeriv i G z) :
    jetProduct F z 0 4 n - jetProduct G z 0 4 n =
      n * iteratedDeriv 1 F z * (iteratedDeriv (n+3) F z - iteratedDeriv (n+3) G z) := by
  unfold jetProduct
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single 1]
  · by_cases hn : n = 0
    · simp [hn]
    rw [show n-1+4=n+3 by omega, Nat.choose_one_right, ← h (1+0) (by omega),mul_sub]
  · intro i hi hi'
    rw [Finset.mem_range] at hi
    by_cases he : i = 0
    · simp [he,hf,hg]
    rw [h (i+0) (by omega),h (n-i+4) (by omega),sub_self]
  · intro hn
    rw [Finset.mem_range] at hn
    simp [show n = 0 by omega]

private lemma jetProduct_diff₁ {n : ℕ}
    (h : ∀ i < n+3, iteratedDeriv i F z = iteratedDeriv i G z) :
    jetProduct F z 1 3 n - jetProduct G z 1 3 n =
      iteratedDeriv 1 F z * (iteratedDeriv (n+3) F z - iteratedDeriv (n+3) G z) := by
  unfold jetProduct
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single 0]
  · simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.zero_add,Nat.sub_zero,
      ← h 1 (by omega), mul_sub]
  · intro i hi hi'
    rw [Finset.mem_range] at hi
    rw [h (i+1) (by omega),h (n-i+3) (by omega),sub_self]
  · simp

private lemma jetProduct_eq₂ {n : ℕ}
    (h : ∀ i < n+3, iteratedDeriv i F z = iteratedDeriv i G z) :
    jetProduct F z 2 2 n = jetProduct G z 2 2 n := by
  unfold jetProduct
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [h (i+2) (by omega),h (n-i+2) (by omega)]

/-- The sole resonance after the second derivative occurs at order seven. -/
theorem unique (hf : Hirota F) (hg : Hirota G)
    (hdf : Differentiable ℂ F) (hdg : Differentiable ℂ G)
    (hf₀ : F z = 0) (hg₀ : G z = 0) (hn : iteratedDeriv 1 F z ≠ 0)
    (h₁ : iteratedDeriv 1 F z = iteratedDeriv 1 G z)
    (h₂ : iteratedDeriv 2 F z = iteratedDeriv 2 G z)
    (h₇ : iteratedDeriv 7 F z = iteratedDeriv 7 G z) : F = G := by
  have he (j : ℕ) : iteratedDeriv j F z = iteratedDeriv j G z := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j < 3
      · interval_cases j
        · simp [hf₀,hg₀]
        · exact h₁
        · exact h₂
      obtain ⟨n,rfl⟩ : ∃ n, j = n+3 := ⟨j-3,by omega⟩
      by_cases hn₄ : n = 4
      · subst n
        exact h₇
      have hm : (n : ℂ)-4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn₄)
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show ((n : ℂ)-4) * iteratedDeriv 1 F z *
          (iteratedDeriv (n+3) F z - iteratedDeriv (n+3) G z) = 0 from ?_)).resolve_left
        (mul_ne_zero hm hn)
      linear_combination jetEquation hf hdf z n - jetEquation hg hdg z n -
        jetProduct_diff₀ hf₀ hg₀ ih + 4 * jetProduct_diff₁ ih - 3 * jetProduct_eq₂ ih
  funext w
  rw [← Complex.taylorSeries_eq_of_entire hdf z w, ← Complex.taylorSeries_eq_of_entire hdg z w]
  simp_rw [he]

end
end Vortex.Hirota
