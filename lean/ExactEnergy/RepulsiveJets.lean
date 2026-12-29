import ExactEnergy.RepulsiveLift

/-!
# Restoring the higher jets for K ≥ 9

The interpolants are zero to first order at the first node. At all
higher nodes they reproduce the translated analytic target and its
derivative. Their curvature is bounded by the explicit summable tail.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

variable {s d c σ : ℝ}

def higherData (F : ℝ → ℝ) (n : ℤ) :=
  if 3 ≤ n ∧ n % 36 ∈ residues then F (n-1) else 0

def higherNorm (s d c : ℝ) :=
  let H := largeProfile s d c
  inputNorm (higherData H) (higherData (deriv H))

lemma higherNorm_small (s d c : ℝ) (n : ℕ) (hn : n < 3) : higherNorm s d c n = 0 := by
  have h : ¬3 ≤ (n:ℤ) := by omega
  simp [higherNorm,inputNorm,higherData,h,jetNorm,nodeJet]

lemma higherNorm_shift (s d c : ℝ) (n : ℕ) :
    higherNorm s d c (n+3) = higherJet s d c n := by
  have he : (n:ℝ) + 3 - 1 = n + 2 := by ring
  simp only [higherNorm,inputNorm,higherData,higherJet,Int.natCast_add,Nat.cast_ofNat,
    Int.cast_add,Int.cast_natCast,Int.cast_ofNat,he,show 3 ≤ (n:ℤ)+3 by omega,true_and]
  split
  · rfl
  · simp [jetNorm,nodeJet]

lemma higherNorm_sum (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 31 < d) (hc : -1 ≤ c) (hc' : c ≤ 4) :
    Summable (higherNorm s d c) ∧
    40145*1380000*(∑' k, higherNorm s d c k) < 1/10^8 := by
  obtain ⟨h,h'⟩ := higherJet_sum hs hs' hd hc hc'
  have he : Summable (higherNorm s d c) := by
    rw [← summable_nat_add_iff 3]
    simp_rw [higherNorm_shift]
    exact h
  refine ⟨he,?_⟩
  rw [← he.sum_add_tsum_nat_add 3,Finset.sum_eq_zero
    (fun k hk => higherNorm_small s d c k (Finset.mem_range.mp hk)),zero_add]
  simp_rw [higherNorm_shift]
  linarith only [h']

structure Restores (H F : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 F
  first : F 1 = 0 ∧ deriv F 1 = 0
  higher : ∀ n ∈ nodes, 3 ≤ n → F n = H (n-1) ∧ deriv F n = deriv H (n-1)
  curvature : ∀ x, 0 ≤ x → |iteratedDeriv 2 F x| ≤ 2 * (1/10^8)

theorem restore_higher (hσ : |σ| = 1) (I : FiniteInverse σ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 31 < d) (hc : -1 ≤ c) (hc' : c ≤ 4) :
    ∃ (P : RadialPair) (F : ℝ → ℝ), Generated P ∧ (∀ x, restore F x = P.f x + σ * P.g x) ∧
      Restores (largeProfile s d c) F := by
  let H := largeProfile s d c
  obtain ⟨h,h'⟩ := higherNorm_sum hs hs' hd hc hc'
  obtain ⟨P,F,⟨a,K,ha,rfl⟩,he,hf,hj,hu⟩ := interpolate hσ I (higherData H) (higherData (deriv H)) h
  refine ⟨_,F,Generated.synthesis ha,he,hf 2,?_,?_,?_⟩
  · simpa [higherData] using hj _ one_mem_nodes
  · intro n hn h₃
    simpa only [higherData,h₃,hn.2,and_self,ite_true] using hj n hn
  · intro x hx
    have hb := hu x hx
    change |iteratedDeriv 2 F x| / 2 ≤ 40145*1380000*(∑' k, higherNorm s d c k) at hb
    linarith only [hb,h']

private lemma remainder {F : ℝ → ℝ} {a n t M : ℝ}
    (hs : ∀ x, a ≤ x → ContDiffAt ℝ 2 F x)
    (hc : ∀ x, a ≤ x → |iteratedDeriv 2 F x| ≤ 2*M) (hn : a ≤ n) (ht : a ≤ t) :
    |F t - (F n + (t-n)*deriv F n)| ≤ M * (t-n)^2 := by
  rcases eq_or_ne n t with rfl|h
  · simp
  have hs' : ContDiffOn ℝ 2 F (uIcc n t) := fun x hx =>
    (hs x ((le_min hn ht).trans hx.1)).contDiffWithinAt
  obtain ⟨u,hu,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h hs'
  have h₁ : ContDiffAt ℝ (1:ℕ) F n := (hs n hn).of_le (by norm_num)
  have h₂ := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) h₁ left_mem_uIcc
  rw [taylorWithinEval_succ,taylor_within_zero_eval,h₂,iteratedDeriv_one] at he
  have hu' := (le_min hn ht).trans hu.1.le
  norm_num [Nat.factorial,smul_eq_mul] at he
  rw [he,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (t-n)),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_right (hc u hu') (sq_nonneg (t-n))]

lemma remote_remainder (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 31 < d)
    (hc : -1 ≤ c) (hc' : c ≤ 4) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    let H := largeProfile s d c
    |H x - (H y + (x-y)*deriv H y)| ≤ (1/10^10)*(x-y)^2 := by
  apply remainder _ _ hy hx
  · intro z hz
    have hn : 1 + (1-s)*z ≠ 0 := by nlinarith
    unfold largeProfile largeFactor
    fun_prop (disch := assumption)
  · intro z hz
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact ((largeProfile_remote hs hs' hd hc hc' hz).2.2.trans
      (remote_decay hd hz).le).trans_eq (by ring)

variable {F : ℝ → ℝ} {n : ℤ} {t : ℝ}

lemma Restores.at_first {H : ℝ → ℝ} (h : Restores H F) (ht : 0 ≤ t) :
    |F t| ≤ (1/10^8)*(t-1)^2 := by
  simpa only [h.first.1,sub_zero] using stationary_taylor h.smooth h.first.2 h.curvature
    zero_le_one ht

lemma Restores.at_higher (h : Restores (largeProfile s d c) F)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 31 < d) (hc : -1 ≤ c) (hc' : c ≤ 4)
    (ht : 2 ≤ t) (hn : n ∈ nodes) (hn' : 3 ≤ n) :
    |largeProfile s d c (t-1) - F t| ≤ (1/10^8+1/10^10)*(t-n)^2 := by
  have hn₀ : (3:ℝ) ≤ n := by exact_mod_cast hn'
  have h₁ := remote_remainder hs hs' hd hc hc'
    (show 1 ≤ t-1 by linarith) (show 1 ≤ (n:ℝ)-1 by linarith)
  dsimp only at h₁
  rw [sub_sub_sub_cancel_right] at h₁
  have h₂ := remainder (fun x _ => h.smooth.contDiffAt (x := x)) h.curvature
    (show (0:ℝ) ≤ n by linarith) (show 0 ≤ t by linarith)
  rw [(h.higher n hn hn').1,(h.higher n hn hn').2] at h₂
  exact (abs_sub_le _ (largeProfile s d c (n-1) + (t-n)*deriv (largeProfile s d c) (n-1)) _).trans (by
    rw [abs_sub_comm _ (F t)]
    linarith only [h₁,h₂])

end Vortex.Repulsive
end
