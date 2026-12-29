import ExactCertificates.FastSamples

/-!
# Short quadrature sums for large interpolation nodes

On nodes at least 25, the first twenty panels are exponentially small.
On the next two panels, only the five highest Fourier coefficients remain.
The estimates below account for both omitted groups and both derivatives.
-/

noncomputable section
namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Spectrum Pole Interpolation Quadrature Metric
open scoped Real
set_option maxHeartbeats 850000
set_option maxRecDepth 4500

private def coeffTotal (l : ℕ) : ℤ :=
  ∑ m : Fin 16, if l < 2*m.val then |coeffA m| + |coeffB m| else 0

private theorem coeff_full : coeffTotal 0 ≤ 176 := by decide +kernel
private theorem coeff_high : coeffTotal 20 ≤ 26 := by decide +kernel

private theorem coeff_bound (m : Fin 16) :
    ‖periodicExpansion.a m‖ ≤ (↑(|coeffA m| + |coeffB m|) : ℝ) := by
  have hw : ‖Pole.w‖ = 1 := by rw [Pole.w, ← z_nat, z, norm_phase]
  change ‖(coeffA m:ℂ) + coeffB m * Pole.w‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_mul, hw, mul_one]
  simp [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]

private theorem panel_point {a b : ℕ} (hb : b < 56) :
    a / 36 ≤ yAt a b ∧ yAt a b ≤ ((a:ℝ)+1) / 36 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (node_bound b hb)
  unfold yAt Quadrature.midpoint edge
  constructor <;> linarith

private theorem point_density {a b l : ℕ} (hb : b < 56) (hl : l ≤ a)
    {M : ℤ} (hm : coeffTotal l ≤ M) {D : ℝ} (hd : 3.1416 ≤ D)
    (hd' : 3.1416^2 * (15/18 - (l:ℝ)/36) ≤ D) (j : Order) (n : ℝ) :
    ‖densityAt j a n (yAt a b)‖ ≤ (M:ℝ) * D := by
  have hn : 0 ≤ D := by linarith only [hd]
  rw [density_eq]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr hm) hn)
  rw [coeffTotal, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [Int.cast_ite, Int.cast_zero]
  by_cases ha : a < 2*m.val
  · rw [ite_eq_left ha, ite_eq_left (hl.trans_lt ha)]
    have hy := panel_point (a := a) hb
    have hly : (l : ℝ)/36 ≤ yAt a b :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by norm_num)).trans hy.1
    have huy : yAt a b ≤ periodicExpansion.u m := by
      have hu : (a:ℝ)+1 ≤ 2*m.val := by exact_mod_cast ha
      change yAt a b ≤ (m.val:ℝ)/18
      linarith only [hu,hy.2]
    have hpa : ‖poleAmplitude j (periodicExpansion.u m) (yAt a b)‖ ≤ D := by
      cases j
      · rw [poleAmplitude,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
          Real.norm_eq_abs,abs_of_pos Real.pi_pos]
        exact Real.pi_lt_d4.le.trans hd
      · rw [poleAmplitude,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos Real.pi_pos,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr huy)]
        exact (mul_le_mul (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2)
          (sub_le_sub (periodicExpansion.upper m) hly) (sub_nonneg.mpr huy)
          (by norm_num)).trans hd'
    rw [coefficient,norm_mul,norm_mul,← Complex.ofReal_sub]
    rw [show ‖Complex.exp ((π:ℂ)*Complex.I*((periodicExpansion.u m - yAt a b : ℝ) : ℂ)*n)‖ = 1
      from norm_phase _ _, mul_one]
    exact mul_le_mul (coeff_bound m) hpa (norm_nonneg _) ((norm_nonneg _).trans (coeff_bound m))
  · rw [ite_eq_right ha, norm_zero]
    split <;> positivity

private theorem high_wave_bound {y : ℝ} (hy : 20/36 ≤ y) :
    ‖rate (width y)⁻¹‖ ≤ 9 ∧ ‖(width y)⁻¹‖ ≤ 2 := by
  have hlow : 1/2 ≤ ‖width y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq,width_real,bandWidth_normSq,h]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20/36) hy 2]
  have ha : ‖(width y)⁻¹‖ ≤ 2 := by
    rw [norm_inv,← one_div,div_le_iff₀ (by linarith only [hlow])]
    linarith only [hlow]
  refine ⟨(rate_norm _).trans ?_,ha⟩
  have hm := div_le_div₀ (by norm_num : (0:ℝ) ≤ 2) ha
    (by norm_num : (0:ℝ) < 433/500) beta_bounds.1
  exact (mul_le_mul Real.pi_lt_d4.le (add_le_add le_rfl hm)
    (by have := beta_pos; unfold h; positivity) (by norm_num)).trans (by norm_num [h])

private theorem decay_point {y Y : ℝ} (hy : 0 ≤ y) (hu : y ≤ Y)
    {N : ℕ} (hn : 3.141592 * (h - h / (3/4 * (h^2 + Y^2))) ≤ -(N:ℝ)/25) :
    (rate (width y)⁻¹).re ≤ -(N:ℝ)/25 := by
  have hh : 0 < h := by norm_num [h]
  have hs := pow_le_pow_left₀ hy hu 2
  have he : (bandWidth y)⁻¹.re / beta = h / (3/4 * (h^2+y^2)) := by
    rw [Complex.inv_re,bandWidth_re,bandWidth_normSq]
    have hb := beta_pos
    field_simp
  have hl : h / (3/4 * (h^2 + Y^2)) ≤ h / (3/4 * (h^2 + y^2)) :=
    div_le_div_of_nonneg_left hh.le (by positivity) (by linarith only [hs])
  rw [width_real,rate_re,he]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hl h) Real.pi_pos.le).trans ?_
  exact (mul_le_mul_of_nonpos_right Real.pi_gt_d6.le
    (by linarith only [hn,Nat.cast_nonneg (α := ℝ) N])).trans hn

private theorem point_wave (i : ℕ) (hi : 25 ≤ position i)
    {y : ℝ} {N : ℕ} (hn : (rate (width y)⁻¹).re ≤ -(N:ℝ)/25)
    {R A : ℝ} (hr : 1 ≤ R)
    (hw : ‖rate (width y)⁻¹‖ ≤ R ∧ ‖(width y)⁻¹‖ ≤ A) :
    ‖waveAt true (derivNo i) (position i) y‖ ≤ R * A * (368/1000)^N := by
  have ht : (25:ℝ) ≤ position i := by exact_mod_cast hi
  have hp : ‖rate (width y)⁻¹‖^(derivNo i) ≤ R := by
    unfold derivNo
    split
    · simpa using hw.1
    · simpa using hr
  have he : Real.exp ((rate (width y)⁻¹).re * position i) ≤ (368/1000)^N := by
    have hx : Real.exp (-1) ≤ 368/1000 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
    have hx' := pow_le_pow_left₀ (Real.exp_pos (-1)).le hx N
    rw [← Real.exp_nat_mul] at hx'
    refine (Real.exp_le_exp.mpr ?_).trans hx'
    apply (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) N)]
  have hA : 0 ≤ A := (norm_nonneg _).trans hw.2
  have hR : 0 ≤ R := le_trans zero_le_one hr
  simp only [waveAt,waveWidth,waveAmplitude,ite_true,norm_mul,norm_pow,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul (mul_le_mul hp hw.2 (norm_nonneg _) hR) he
    (Real.exp_pos _).le (by positivity)

private def sampledPanel (a i j : ℕ) : ℂ :=
  ∑ b ∈ Finset.range 56, ((1/72 * Quadrature.w b : ℝ) : ℂ) *
    waveAt true (derivNo i) (position i) (yAt a b) *
    densityAt (which j) a (freq j) (yAt a b)

private theorem panel_bound (a i j : ℕ) {W D : ℝ}
    (hw : ∀ b < 56, ‖waveAt true (derivNo i) (position i) (yAt a b)‖ ≤ W)
    (hd : ∀ b < 56, ‖densityAt (which j) a (freq j) (yAt a b)‖ ≤ D) :
    ‖sampledPanel a i j‖ ≤ 1/72 * (201/100) * W * D := by
  have hw' := (norm_nonneg _).trans (hw 0 (by decide))
  have hd' := (norm_nonneg _).trans (hd 0 (by decide))
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left total_bound (by norm_num : (0:ℝ) ≤ 1/72)) hw') hd')
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb => ?_
  have hb' := Finset.mem_range.mp hb
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/72)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hw _ hb') (by positivity))
    (hd _ hb') (norm_nonneg _) (by positivity)

private theorem early_panel (a i j : ℕ) (ha : a < 20) (hi : 25 ≤ position i) :
    ‖sampledPanel a i j‖ ≤ 1/72 * (201/100) * (16*4*(368/1000)^57) * (176*10) := by
  apply panel_bound
  · intro b hb
    obtain ⟨hl,hu⟩ := panel_point (a := a) hb
    have h₀ : 0 ≤ yAt a b := le_trans (by positivity) hl
    have h₁ : yAt a b ≤ 20/36 := by
      have ha' : (a:ℝ)+1 ≤ 20 := by exact_mod_cast ha
      linarith only [hu,ha']
    have hmem := mem_closedBall_self (x := (yAt a b:ℂ)) (by norm_num : (0:ℝ) ≤ 1/36)
    exact point_wave i hi (decay_point h₀ h₁ (by norm_num [h])) (by norm_num)
      ⟨transformed_norm hmem,amplitude_bound hmem⟩
  · intro b hb
    simpa using point_density hb (Nat.zero_le a) coeff_full
      (D := 10) (by norm_num) (by norm_num) (which j) (freq j)

private theorem late_panel (a i j : ℕ) (ha : 20 ≤ a) (hi : 25 ≤ position i)
    {N : ℕ} (hn : 3.141592 * (h - h / (3/4 * (h^2 + (((a:ℝ)+1)/36)^2))) ≤ -(N:ℝ)/25) :
    ‖sampledPanel a i j‖ ≤ 1/72 * (201/100) * (9*2*(368/1000)^N) * (26*4) := by
  apply panel_bound
  · intro b hb
    obtain ⟨hl,hu⟩ := panel_point (a := a) hb
    have h₀ : 20/36 ≤ yAt a b := by
      have ha' : (20:ℝ) ≤ a := by exact_mod_cast ha
      linarith only [hl,ha']
    exact point_wave i hi (decay_point (le_trans (by norm_num) h₀) hu hn) (by norm_num)
      (high_wave_bound h₀)
  · intro b hb
    simpa using point_density hb ha coeff_high
      (D := 4) (by norm_num) (by norm_num) (which j) (freq j)

private theorem prefix_eq (i j : ℕ) :
    ∑ s ∈ Finset.range 1232, waveTerm s i * densityTerm s j =
      ∑ a ∈ Finset.range 22, sampledPanel a i j := by
  rw [← Fin.sum_univ_eq_sum_range (fun s => waveTerm s i * densityTerm s j)]
  rw [← (finProdFinEquiv (m := 22) (n := 56)).sum_comp
    (fun s => waveTerm s.val i * densityTerm s.val j), Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sampledPanel,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hq : ((finProdFinEquiv (a,b)).val / 56) = a.val := by
    exact congrArg (fun p : Fin 22 × Fin 56 => p.1.val) (finProdFinEquiv.symm_apply_apply (a,b))
  have hr : ((finProdFinEquiv (a,b)).val % 56) = b.val := by
    exact congrArg (fun p : Fin 22 × Fin 56 => p.2.val) (finProdFinEquiv.symm_apply_apply (a,b))
  simp only [waveTerm,densityTerm,hq,hr]

theorem samples_truncated (i j : ℕ) (hi : 25 ≤ position i) :
    ‖bandSum true (which j) (freq j) (position i) (derivNo i) -
      ∑ s ∈ Finset.range 448, waveTerm (1232+s) i * densityTerm (1232+s) j‖ ≤ 1/10^18 := by
  rw [samples_eq, show 1680=1232+448 by decide, Finset.sum_range_add, add_sub_cancel_right,
    prefix_eq, Finset.sum_range_succ, Finset.sum_range_succ]
  have h₀ := (norm_sum_le _ (fun a => sampledPanel a i j)).trans
    (Finset.sum_le_sum (s := Finset.range 20) (fun a ha =>
      early_panel a i j (Finset.mem_range.mp ha) hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h₀
  have h₁ := late_panel 20 i j le_rfl hi (N := 51) (by norm_num [h])
  have h₂ := late_panel 21 i j (by decide) hi (N := 46) (by norm_num [h])
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂).trans
  norm_num

/-- Includes both the quadrature error and the omitted samples, in dyadic units. -/
def tailRadius : ℕ := 341000000000000000000

theorem samples_truncated_scaled (i j : ℕ) (hi : 25 ≤ position i)
    (hi' : position i ≤ 85) (hj' : freq j ≤ 85) :
    |iteratedDeriv (derivNo i) (poleDual (which j) (freq j)) (position i) -
        (∑ s ∈ Finset.range 448, waveTerm (1232+s) i * densityTerm (1232+s) j).re|
      * 2^128 ≤ (tailRadius : ℝ) := by
  have h₀ := band_derivative_scaled true (which j) (derivNo i)
    (Int.natCast_nonneg (freq j)) (by exact_mod_cast hj') (Nat.cast_nonneg (position i))
    (by exact_mod_cast hi')
  simp only [ite_true] at h₀
  have h₁ := (Complex.abs_re_le_norm _).trans (samples_truncated i j hi)
  rw [Complex.sub_re] at h₁
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sub_le _ (bandSum true (which j)
    (freq j) (position i) (derivNo i)).re _) (by positivity : (0:ℝ) ≤ 2^128))
  rw [add_mul]
  apply (add_le_add h₀ (mul_le_mul_of_nonneg_right h₁ (by positivity))).trans
  unfold derivNo
  split <;> norm_num [tailRadius,bandRadius]

end TriangularVortexLattices.ExactCertificates.Bounds

