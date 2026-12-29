import ExactEnergy.Attractive
import ExactEnergy.Orbit

/-!
# Sharpness at the attractive endpoint

Choose a rectangle with one fixed short period 1/r and a second period
N r. The difference of two orthogonal superpositions vanishes on the
central Fourier row, leaving only negative weights. On the next row N
terms have a uniform negative upper bound. This proves divergence
directly on admissible cells, without taking a plane limit of sections.
-/

open SQ SQ.Torus Set Filter Topology MeasureTheory
open scoped Real
noncomputable section
namespace Vortex

variable {T : Torus} {K : ℕ}

/-- Limiting high-frequency value of the positive-thickness multiplier. -/
theorem tendsto_F_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (F a) atTop (𝓝 (1 / (√π * a))) := by
  let f (r y : ℝ) := Real.exp (-((y / r) ^ 2) - 2 * a * y)
  let g (y : ℝ) := Real.exp (-(2 * a) * y)
  have hn : -(2 * a) < 0 := by linarith
  have h : Tendsto (fun r => ∫ y in Ioi (0 : ℝ), f r y) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), g y)) := by
    apply tendsto_integral_filter_of_dominated_convergence g _ _ (integrableOn_exp_mul_Ioi hn 0)
    · filter_upwards with y
      have hy : Tendsto (fun r : ℝ => y / r) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have he := Real.continuous_exp.continuousAt.tendsto.comp
        (((hy.pow 2).neg).sub_const (2 * a * y))
      simpa only [f, g, Function.comp_def, zero_pow two_ne_zero, neg_zero, zero_sub, neg_mul]
        using he
    · filter_upwards with r
      exact (show Continuous (f r) by unfold f; fun_prop).aestronglyMeasurable
    · filter_upwards with r
      filter_upwards with y
      unfold f g
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      linarith [sq_nonneg (y / r)]
  have he : 2 / √π * (∫ y in Ioi (0 : ℝ), g y) = 1 / (√π * a) := by
    unfold g
    rw [integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero]
    have hp : 0 < √π := by positivity
    field_simp
  rw [← he]
  refine (h.const_mul (2 / √π)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact (F_eq_rescaled_integral a hr).symm

lemma exists_negative_band {a b : ℝ} (ha : 0 ≤ a) (hb : √π * a < b) :
    ∃ r : ℝ, 0 < r ∧ 1 - b * F a r < 0 := by
  have hb' : 0 < b := lt_of_le_of_lt (by positivity) hb
  rcases ha.eq_or_lt with h|h
  · refine ⟨2 / b, by positivity, ?_⟩
    rw [← h, F_zero_thickness, mul_div_cancel₀ _ hb'.ne']
    norm_num
  · have he : 1 / b < 1 / (√π * a) := one_div_lt_one_div_of_lt (by positivity) hb
    obtain ⟨r,hr,hr'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_F_atTop h).eventually (lt_mem_nhds he))).exists
    exact ⟨r, hr, sub_neg.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hb').mp hr')⟩

private lemma rectangle_area {r : ℝ} (hr : 0 < r) (N : ℕ) :
    crs (↑(1/r) : ℂ) (↑((N : ℝ) * r) * Complex.I) = N := by
  simp [crs]
  field_simp

private def rectangle {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N) : Torus where
  ω := basisOfLinearIndependentOfCardEqFinrank
    (independent_of_area ((rectangle_area hr N).trans_ne (by positivity)))
    (Module.finrank_eq_card_basis Complex.basisOneI).symm
  N := N
  N_pos := hN
  area := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact rectangle_area hr N

private lemma rectangle_sk {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N) (k : Label) :
    sk (rectangle hr hN) k = ((k 0 : ℝ) / N / r)^2 + ((k 1 : ℝ) * r)^2 := by
  have he : (rectangle hr hN).ak k =
      (↑((k 0 : ℝ) / N / r) : ℂ) + ↑((k 1 : ℝ) * r) * Complex.I := by
    simp only [ak, lat, clat, rectangle, coe_basisOfLinearIndependentOfCardEqFinrank,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  rw [sk, he, Complex.sq_norm, Complex.normSq_add_mul_I]

private lemma rectangle_noncentral {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N)
    {k : Label} (hk : k 1 ≠ 0) : r ≤ √(sk (rectangle hr hN) k) := by
  rw [rectangle_sk, Real.le_sqrt hr.le (by positivity), mul_pow]
  have hk' : (1 : ℝ) ≤ (k 1 : ℝ)^2 := by
    exact_mod_cast (show (1 : ℤ) ≤ (k 1)^2 by nlinarith [sq_pos_of_ne_zero hk])
  nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg r), sq_nonneg ((k 0 : ℝ) / N / r)]

private lemma rectangle_row {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N) (i : Fin N) :
    sk (rectangle hr hN) ![(i.val:ℤ),1] ≤ (1 / r)^2 + r^2 := by
  have hi : (i.val : ℝ) / N ≤ 1 := (div_le_iff₀ (by positivity : (0 : ℝ) < N)).mpr
    (by rw [one_mul]; exact_mod_cast i.isLt.le)
  simp only [rectangle_sk, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast,
    Int.cast_one, one_mul]
  exact add_le_add_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hi hr.le) 2) _

/-- A tuple with one distinguished component has exactly the energy of
one pair difference at the critical coupling, for any number of components. -/
theorem multiEnergy_one_outlier (hK : 1 < K) (x y : State T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (i : Fin K) :
    multiEnergy a b (criticalAlpha K) (fun j => if j = i then x else y) = pairEnergy a b x y := by
  let U : Fin K → State T := fun j => if j = i then x else y
  let s := Finset.univ.erase i
  have hcard : (s.card : ℝ) = (K : ℝ) - 1 := by
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hi : U i = x := ite_eq_left rfl
  have hj (j : Fin K) (hj : j ∈ s) : U j = y := ite_eq_right (Finset.mem_erase.mp hj).1
  have hs (v : State T) : (∑ j, pairEnergy a b v (U j)) =
      pairEnergy a b v x + ((K : ℝ) - 1) * pairEnergy a b v y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, ← hcard]
    congr 1
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun j h => by rw [hj j h])
  have he : (∑ l, ∑ j, pairEnergy a b (U l) (U j)) =
      2 * ((K : ℝ) - 1) * pairEnergy a b x y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, hs, pairEnergy_self, zero_add]
    have ht : (∑ l ∈ s, ∑ j, pairEnergy a b (U l) (U j)) =
        ((K : ℝ) - 1) * pairEnergy a b x y := by
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun l h => ?_
      rw [hj l h, hs, pairEnergy_self, mul_zero, add_zero, pairEnergy_symm]
    rw [ht]
    ring
  have hn : 0 < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hK)
  change multiEnergy _ _ _ U = _
  rw [multiEnergy_critical _ ha _ hK, he, criticalAlpha]
  field_simp

private theorem rectangle_pair_upper {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hr : 0 < r) (hw : 1 - b * F a r < 0) {N : ℕ} (hN : 2 < N) :
    ∃ (S : Torus) (x y : State S),
      pairEnergy a b x y ≤ (N : ℝ) * ((1 - b * F a r) * G 1 ((1 / r)^2 + r^2)) := by
  classical
  have hN' : 0 < N := by omega
  let S := rectangle hr hN'
  obtain ⟨u⟩ := state_nonempty S
  obtain ⟨x,y,hxy⟩ := exists_row_pair u.phase hN
  let f (k : Label) := w a b (sk S k) * pairPower x y k
  have hle (k : Label) (hk : k 1 ≠ 0) : w a b (sk S k) ≤
      (1 - b * F a r) * G 1 (sk S k) := by
    apply mul_le_mul_of_nonneg_right _ (G_pos _ _).le
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_left ((F_strictMonoOn a).monotoneOn hr.le
      (Real.sqrt_nonneg _) (rectangle_noncentral hr hN' hk)) hb.le
  have hn (k : Label) : f k ≤ 0 := by
    by_cases hk : k 1 = 0
    · simp only [f, (hxy k).1 hk, mul_zero, le_refl]
    · exact mul_nonpos_of_nonpos_of_nonneg ((hle k hk).trans
        (mul_nonpos_of_nonpos_of_nonneg hw.le (G_pos _ _).le)) (sq_nonneg _)
  let row (i : Fin N) : Label := ![(i.val:ℤ),1]
  have hi : Function.Injective row := by
    intro i j he
    exact Fin.ext (by simpa [row] using congrFun he 0)
  have hrow (i : Fin N) : f (row i) ≤ (1 - b * F a r) * G 1 ((1 / r)^2 + r^2) := by
    unfold f
    rw [(hxy (row i)).2 rfl, mul_one]
    refine (hle (row i) one_ne_zero).trans ?_
    apply mul_le_mul_of_nonpos_left _ hw.le
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left (rectangle_row hr hN' i) (by positivity))
  let s := Finset.univ.image row
  have hsum : (∑' k : Label, f k) ≤ ∑ k ∈ s, f k := by
    have ht := (summable_pairEnergy x y ha b).neg.sum_le_tsum s
      (fun k _ => neg_nonneg.mpr (hn k))
    change (∑ k ∈ s, -f k) ≤ ∑' k, -f k at ht
    rw [Finset.sum_neg_distrib, tsum_neg, neg_le_neg_iff] at ht
    exact ht
  refine ⟨S,x,y,hsum.trans ?_⟩
  unfold s
  rw [Finset.sum_image hi.injOn]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)

/-- The attractive endpoint is unbounded below above the sign threshold,
for every number of components greater than one. -/
theorem not_boundedBelow_critical (hK : 1 < K) {a b : ℝ} (ha : 0 ≤ a) (hb : √π * a < b) :
    ¬ BddBelow (allMultiEnergies K a b (criticalAlpha K)) := by
  obtain ⟨r,hr,hw⟩ := exists_negative_band ha hb
  have hn := tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg
    (mul_neg_of_neg_of_pos hw (G_pos 1 ((1 / r)^2 + r^2)))
  rw [not_bddBelow_iff]
  intro c
  obtain ⟨N,hN,hc⟩ := ((eventually_gt_atTop (2 : ℕ)).and
    (hn.eventually (eventually_lt_atBot c))).exists
  obtain ⟨S,x,y,he⟩ := rectangle_pair_upper ha (lt_of_le_of_lt (by positivity) hb) hr hw hN
  let i : Fin K := ⟨0,by omega⟩
  exact ⟨_, ⟨S,_,multiEnergy_one_outlier hK x y ha b i⟩, he.trans_lt hc⟩

/-- Sharp attractive endpoint, including attainment and all equality cases. -/
theorem attractive_endpoint (hK : 1 < K) {a b : ℝ} (ha : 0 ≤ a) :
    (BddBelow (allMultiEnergies K a b (criticalAlpha K)) ↔ b ≤ √π * a) ∧
    (b ≤ √π * a → IsLeast (allMultiEnergies K a b (criticalAlpha K)) 0 ∧
      ∀ (S : Torus) (U : Fin K → State S),
        multiEnergy a b (criticalAlpha K) U = 0 ↔ Coincident U) := by
  exact ⟨⟨fun h => le_of_not_gt (fun hb => not_boundedBelow_critical hK ha hb h),
    fun hb => ⟨0,(critical_minimum hK ha hb).1.2⟩⟩, critical_minimum hK ha⟩

end Vortex
end
