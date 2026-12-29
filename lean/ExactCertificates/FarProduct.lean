module

public import ExactCertificates.FarFactors

/-!
# The global quadratic lower bound for the periodic sine product

A period is divided into its fifteen successive gaps. Each half-gap uses
the chord inequality for one sine, the endpoint product bound for the
other fourteen factors and the certified node and midpoint tables.
-/

@[expose] public section
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real Set
namespace Far

private theorem rest_node {r : ℤ} (hr : r ∈ residues) : 81/20 ≤ rest r r := by
  have h := nodeQ_lower hr
  rw [nodeQ_eq] at h
  have hp : 4*(π/36)^2 ≤ 1/30 := by nlinarith [pi_pos,pi_lt_d4]
  linarith only [h, mul_le_mul_of_nonneg_right hp (rest_nonneg r r)]

private theorem segment {n : ℤ} {m v : ℝ} (hr : n % 36 ∈ residues)
    (hn : 0 ≤ n) (hn' : n ≤ 36) (hm : |m-n| ≤ 18)
    (hs : ∀ j ∈ residues.erase (n%36), SameSide ((n:ℝ)-j) (m-j))
    (hp : 1/20 * (m-n)^2 ≤ periodicProduct m) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    1/20 * ((1-v)*(n:ℝ)+v*m-n)^2 ≤ periodicProduct ((1-v)*(n:ℝ)+v*m) := by
  have he (z : ℝ) : periodicProduct z = factor (z-n) * rest (n%36) z := by
    rw [split z hr]
    by_cases h : n = 36
    · subst n
      norm_num
      rw [← factor_period (z-36),sub_add_cancel]
      exact Or.inl rfl
    rw [Int.emod_eq_of_lt hn (by omega)]
  have hj : 81/20 ≤ rest (n%36) n := by
    have h := rest_node hr
    by_cases h' : n = 36
    · subst n
      norm_num at h ⊢
      simpa only [zero_add] using (h.trans_eq (rest_period 0 0).symm)
    rw [Int.emod_eq_of_lt hn (by omega)] at h ⊢
    exact h
  have hl : 1/20 * (m-n)^2 ≤ factor (m-n) * min (rest (n%36) n) (rest (n%36) m) := by
    rw [mul_min_of_nonneg _ _ (factor_nonneg _), ← he]
    refine le_min ?_ hp
    refine le_trans ?_ (mul_le_mul (factor_lower hm) hj (by norm_num) (factor_nonneg _))
    exact le_of_eq (by ring)
  have hd := rest_lower hs (sub_nonneg.mpr hv') hv (sub_add_cancel _ _)
  rw [he, show (1-v)*(n:ℝ)+v*m-n = v*(m-n) by ring]
  refine le_trans ?_ (mul_le_mul (factor_chord hm hv hv') hd
    (le_min (rest_nonneg _ _) (rest_nonneg _ _)) (factor_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg v)]

private theorem pairs :
    ∀ p ∈ consecutivePairs, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 36 ∧
      ∀ n ∈ ({p.1,p.2} : Finset ℤ), n%36 ∈ residues ∧
      ∀ j ∈ residues.erase (n%36),
        (0 < n-j ∧ n-j < 36 ∧ 0 < p.1+p.2-2*j ∧ p.1+p.2-2*j < 72) ∨
        (-36 < n-j ∧ n-j < 0 ∧ -72 < p.1+p.2-2*j ∧ p.1+p.2-2*j < 0) := by
  decide +kernel

private theorem gap {a b n : ℤ} (h : (a,b) ∈ consecutivePairs) (hn : n = a ∨ n = b)
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let m := ((a:ℝ)+b)/2
    1/20 * ((1-v)*(n:ℝ)+v*m-n)^2 ≤ periodicProduct ((1-v)*(n:ℝ)+v*m) := by
  obtain ⟨ha,hab,hb,hj⟩ := pairs _ h
  obtain ⟨hr,hj'⟩ := hj n (by simpa using hn)
  dsimp only at ha hab hb hj' ⊢
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  have hb' : (b:ℝ) ≤ 36 := by exact_mod_cast hb
  refine segment hr (by omega) (by omega) ?_ ?_ ?_ hv hv'
  · rw [abs_le]
    rcases hn with rfl|rfl <;> constructor <;> linarith
  · intro j hj''
    rcases hj' j hj'' with ⟨h₀,h₁,h₂,h₃⟩|⟨h₀,h₁,h₂,h₃⟩
    · left
      refine ⟨⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩, ?_⟩
      have h₂' : (0:ℝ) < a + b - 2*(j:ℝ) := by exact_mod_cast h₂
      have h₃' : (a:ℝ) + b - 2*(j:ℝ) < 72 := by exact_mod_cast h₃
      constructor <;> linarith
    · right
      refine ⟨⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩, ?_⟩
      have h₂' : (-72:ℝ) < a + b - 2*(j:ℝ) := by exact_mod_cast h₂
      have h₃' : (a:ℝ) + b - 2*(j:ℝ) < 0 := by exact_mod_cast h₃
      constructor <;> linarith
  · have h₀ := midpoint_product h
    rcases hn with rfl|rfl <;> linarith only [h₀]

private theorem cover {x : ℝ} (hx : 0 ≤ x) (hx' : x < 36) :
    ∃ a b : ℤ, (a,b) ∈ consecutivePairs ∧ (a:ℝ) ≤ x ∧ x ≤ b := by
  have tab : ∀ i : Fin 36, ∃ p ∈ consecutivePairs, p.1 ≤ (i.val:ℤ) ∧ (i.val:ℤ) < p.2 :=
    by decide +kernel
  let i : Fin 36 := ⟨⌊x⌋₊, Nat.floor_lt hx |>.mpr (by simpa using hx')⟩
  obtain ⟨⟨a,b⟩,hp,ha,hb⟩ := tab i
  refine ⟨a,b,hp, ?_, ?_⟩
  · exact (show (a:ℝ) ≤ i.val by exact_mod_cast ha).trans (Nat.floor_le hx)
  · exact (Nat.lt_floor_add_one x).le.trans
      (show (i.val:ℝ) + 1 ≤ b by exact_mod_cast (show (i.val:ℤ) + 1 ≤ b from hb))

theorem period_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x < 36) :
    ∃ n : ℤ, 0 ≤ n ∧ n%36 ∈ residues ∧ 1/20 * (x-n)^2 ≤ periodicProduct x := by
  obtain ⟨a,b,h,ha,hb⟩ := cover hx hx'
  obtain ⟨ha',hab,_,hj⟩ := pairs _ h
  dsimp only at ha' hab hj
  let m := ((a:ℝ)+b)/2
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  rcases le_total x m with h₁ | h₂
  · refine ⟨a,ha',(hj a (by simp)).1,?_⟩
    have h₀ : 0 < m-a := by unfold m; linarith
    have hv := div_nonneg (sub_nonneg.mpr ha) h₀.le
    have h' := gap h (n := a) (Or.inl rfl) hv ((div_le_one h₀).mpr (by linarith))
    have he : (1-(x-a)/(m-a))*(a:ℝ)+(x-a)/(m-a)*m = x := by field_simp; ring
    exact he ▸ (show 1/20 * ((1-(x-a)/(m-a))*(a:ℝ)+(x-a)/(m-a)*m-a)^2 ≤
      periodicProduct ((1-(x-a)/(m-a))*(a:ℝ)+(x-a)/(m-a)*m) from h')
  · refine ⟨b,by omega,(hj b (by simp)).1,?_⟩
    have h₀ : 0 < b-m := by unfold m; linarith
    have hv := div_nonneg (sub_nonneg.mpr hb) h₀.le
    have h' := gap h (n := b) (Or.inr rfl) hv ((div_le_one h₀).mpr (by linarith))
    have he : (1-(b-x)/(b-m))*(b:ℝ)+(b-x)/(b-m)*m = x := by field_simp; ring
    exact he ▸ (show 1/20 * ((1-(b-x)/(b-m))*(b:ℝ)+(b-x)/(b-m)*m-b)^2 ≤
      periodicProduct ((1-(b-x)/(b-m))*(b:ℝ)+(b-x)/(b-m)*m) from h')

end Far

/-- The estimate in §8 on the half-line, valid as soon as a whole period has elapsed. -/
theorem periodicProduct_far {t : ℝ} (ht : 36 ≤ t) :
    1/20 * integerDist nodes t ^ 2 ≤ periodicProduct t := by
  let k := ⌊t/36⌋
  let x := t - (k:ℝ)*36
  have hk : 1 ≤ k := Int.le_floor.mpr (by push_cast; linarith)
  have hx : 0 ≤ x := by unfold x k; linarith [Int.floor_le (t/36)]
  have hx' : x < 36 := by unfold x k; linarith [Int.lt_floor_add_one (t/36)]
  obtain ⟨n,hn,hr,h⟩ := Far.period_bound hx hx'
  have hN : n + k*36 ∈ nodes := ⟨by omega,by rwa [Int.add_mul_emod_self_right]⟩
  have he := periodicProduct_periodic.zsmul k x
  rw [zsmul_eq_mul,show x + (k:ℝ)*36 = t by unfold x; ring] at he
  have hd := integerDist_le hN t
  push_cast at hd
  rw [show t - ((n:ℝ)+k*36) = x-n by unfold x; ring] at hd
  have hs := pow_le_pow_left₀ (integerDist_nonneg _ _) hd 2
  rw [sq_abs] at hs
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1/20)).trans (h.trans_eq he.symm)

end
end TriangularVortexLattices.ExactCertificates
