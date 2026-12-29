import ExactFourier.Interlaced

/-!
# Distance to a triangular eigenline

The translates of one one-flux wave form a tight frame in the prescribed
phase space. We estimate the mass away from the line whose two eigenvalues
are closest to the two overlaps. Completeness applied to that line itself
accounts for repetitions in the frame.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate InnerProductSpace

namespace Vortex
noncomputable section

set_option maxHeartbeats 600000

namespace JointDistance

variable {T S : Torus} {p : T.Phase}

private lemma chord {a z : ℂ} (h : |crs a z| ≤ 1 / 2) :
    4 * |crs a z| ≤ ‖mode a z - 1‖ := by
  have hp : |π * crs a z| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hp
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hs
  rw [mode, show 2 * (π : ℂ) * Complex.I * (crs a z : ℂ) =
      Complex.I * ((2 * (π * crs a z) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma generator_length {r : ℂ} (hr : ‖r‖ = 1) (i : Fin 2) :
    √triBeta * ‖(triRot r hr).ω i‖ = 1 := by
  apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
  rw [mul_pow, Real.sq_sqrt triBeta_pos.le, one_pow]
  fin_cases i
  · simpa [lat, clat, eisNorm] using triRot_shell r hr ![1,0]
  · simpa [lat, clat, eisNorm] using triRot_shell r hr ![0,1]

/-- Round both coordinates in the small cell. The characters see the two
remaining coordinates, with signs exchanged by the symplectic pairing. -/
private lemma reduce (hS : S.N = 1) (hl : ∀ i, √triBeta * ‖S.ω i‖ = 1) (d : ℂ) :
    ∃ j, 4 * (√triBeta * ‖d - S.lat j‖) ≤
      ‖mode (S.ω 0) d - 1‖ + ‖mode (S.ω 1) d - 1‖ := by
  obtain ⟨x,y,hxy⟩ := S.coords d
  let j : Label := ![round x, round y]
  let X := x - (round x : ℝ)
  let Y := y - (round y : ℝ)
  have he : d - S.lat j = (X : ℂ) * S.ω 0 + (Y : ℂ) * S.ω 1 := by
    rw [hxy]
    simp only [j, lat, clat, Matrix.cons_val_zero, Matrix.cons_val_one, X, Y]
    push_cast
    ring
  have hx : crs (S.ω 1) (d - S.lat j) = -X := by
    rw [he]
    simpa [S.area, hS] using crs_comb 0 1 X Y (S.ω 0) (S.ω 1)
  have hy : crs (S.ω 0) (d - S.lat j) = Y := by
    rw [he]
    simpa [S.area, hS] using crs_comb 1 0 X Y (S.ω 0) (S.ω 1)
  have hm (i : Fin 2) : mode (S.ω i) (S.lat j) = 1 := by
    fin_cases i
    · simpa [ak, hS, lat, clat] using S.mode_lat ![1,0] j
    · simpa [ak, hS, lat, clat] using S.mode_lat ![0,1] j
  have h₀ := chord (a := S.ω 0) (z := d - S.lat j) (by rw [hy]; exact abs_sub_round y)
  have h₁ := chord (a := S.ω 1) (z := d - S.lat j) (by rw [hx, abs_neg]; exact abs_sub_round x)
  rw [hy, mode_sub, hm, div_one] at h₀
  rw [hx, abs_neg, mode_sub, hm, div_one] at h₁
  have hn : √triBeta * ‖d - S.lat j‖ ≤ |X| + |Y| := by
    rw [he]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_add, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_left_comm _ |X|, mul_left_comm _ |Y|, hl, hl, mul_one, mul_one]
  exact ⟨j, by linarith⟩

private lemma ak_sub (T : Torus) (k l : Label) : T.ak (k - l) = T.ak k - T.ak l := by
  rw [sub_eq_add_neg, ak_add, show T.ak (-l) = -T.ak l by rw [ak, lat_neg, neg_div, ak],
    sub_eq_add_neg]

private lemma separation (hc : T.Subperiod S) (hS : S.N = 1)
    (hl : ∀ i, √triBeta * ‖S.ω i‖ = 1) {s : ℝ}
    (hmin : ∀ k : Label, k ≠ 0 → s ≤ √triBeta * ‖T.ak k‖)
    {k : Label} (hk : ¬ ∃ j, T.ak k = S.lat j) :
    4 * s ≤ ‖mode (S.ω 0) (T.ak k) - 1‖ + ‖mode (S.ω 1) (T.ak k) - 1‖ := by
  obtain ⟨j,hj⟩ := reduce hS hl (T.ak k)
  obtain ⟨l,hl'⟩ := hc.ak j
  rw [ak, hS, Nat.cast_one, div_one] at hl'
  have hne : k - l ≠ 0 := fun h => hk ⟨j, (congrArg T.ak (sub_eq_zero.mp h)).trans hl'.symm⟩
  rw [hl', ← ak_sub] at hj
  exact (mul_le_mul_of_nonneg_left (hmin _ hne) (by norm_num : (0 : ℝ) ≤ 4)).trans hj

private abbrev Index (T : Torus) := Fin 2 → Fin T.N

private def wave (v : Sp p) (k : Index T) : Sp p := (rep p).U (boxZ k) v

private lemma wave_unit {v : Sp p} (hv : ‖v‖ = 1) (k : Index T) :
    ‖wave v k‖ = 1 := ((rep p).norm_U _ v).trans hv

private lemma wave_periodic {v : Sp p} (hq : QuasiPeriodic S.ω v.fn) (k : Index T) :
    QuasiPeriodic S.ω (wave v k).fn := quasiPeriodic_magTrans hq (T.ak (boxZ k))

private lemma eigen {v : Sp p} (hv : ‖v‖ = 1) (hq : QuasiPeriodic S.ω v.fn)
    {a j : Label} (ha : T.ak a = S.lat j) :
    ‖A v a‖ = 1 ∧ (rep p).U a v = A v a • v := by
  obtain ⟨c,hc,he⟩ := hq j
  have hu : (rep p).U a v = c • v := by
    apply Subtype.ext
    change magTrans (T.ak a) v.fn = c • v.fn
    rw [ha]
    exact funext he
  have hA : A v a = c := by
    rw [A_def, hu, inner_smul_right, inner_self_eq_one_of_norm_eq_one hv, mul_one]
  rw [hA]
  exact ⟨hc,hu⟩

private lemma move (v : Sp p) (i k : Index T) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ wave v k = c • (rep p).U (boxZ k - boxZ i) (wave v i) := by
  refine ⟨(ph T.N (det2 (boxZ k - boxZ i) (boxZ i)))⁻¹, by rw [norm_inv, norm_ph, inv_one], ?_⟩
  rw [wave, wave, (rep p).U_mul, sub_add_cancel, inv_smul_smul₀ (ph_ne_zero _ _)]

private lemma same_line {v : Sp p} (hv : ‖v‖ = 1) (hq : QuasiPeriodic S.ω v.fn)
    {i k : Index T} {j : Label} (hd : T.ak (boxZ k - boxZ i) = S.lat j) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ wave v k = c • wave v i := by
  obtain ⟨c,hc,he⟩ := move v i k
  obtain ⟨hd',he'⟩ := eigen (wave_unit hv i) (wave_periodic hq i) hd
  rw [he', smul_smul] at he
  exact ⟨_, by rw [norm_mul, hc, hd', one_mul], he⟩

private lemma chord_eq {v : Sp p} (hv : ‖v‖ = 1) (hq : QuasiPeriodic S.ω v.fn)
    {a j : Label} (ha : T.ak a = S.lat j) (i k : Index T) :
    ‖mode (T.ak a) (T.ak (boxZ k - boxZ i)) - 1‖ = ‖A (wave v k) a - A (wave v i) a‖ := by
  obtain ⟨c,hc,he⟩ := move v i k
  have ht : Translated (State.mk p (wave v i) (wave_unit hv i))
      (State.mk p (wave v k) (wave_unit hv k)) (T.ak (boxZ k - boxZ i)) :=
    ⟨c,hc,congrArg Sp.fn he⟩
  have hA : A (wave v k) a = mode (T.ak a) (T.ak (boxZ k - boxZ i)) * A (wave v i) a :=
    ht.A_eq a
  rw [hA, ← sub_one_mul, norm_mul, (eigen (wave_unit hv i) (wave_periodic hq i) ha).1, mul_one]

private lemma frame {v : Sp p} (hv : ‖v‖ = 1) (w : Sp p) :
    ∑ k, ‖⟪w,wave v k⟫_ℂ‖ ^ 2 = T.N * ‖w‖ ^ 2 := by
  have h := (rep p).completeness T.N_pos Sp.finrank_le w v w v
  rw [inner_self_eq_one_of_norm_eq_one hv, mul_one, inner_self_eq_norm_sq_to_K] at h
  simp only [Complex.mul_conj'] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

/-- Use the adjoint translation on the residual, so its frame coefficients
are exactly the original coefficients times the eigenvalue errors. -/
private lemma variance (u : State T) {v : Sp u.phase} (hv : ‖v‖ = 1)
    (hq : QuasiPeriodic S.ω v.fn) {a j : Label} (ha : T.ak a = S.lat j) :
    ∑ k, ‖A (wave v k) a - A u.u a‖ ^ 2 * ‖⟪u.u,wave v k⟫_ℂ‖ ^ 2 =
      T.N * (1 - q u a) := by
  let w := (rep u.phase).U (-a) u.u - conj (A u.u a) • u.u
  have hw : ‖w‖ ^ 2 = 1 - q u a := by
    dsimp only [w]
    rw [norm_sub_sq (𝕜 := ℂ), (rep u.phase).norm_U, u.unit, norm_smul, Complex.norm_conj,
      u.unit, inner_smul_right, ← (rep u.phase).inner_U_right, ← A_def, Complex.conj_mul',
      ← Complex.ofReal_pow, q]
    change 1 ^ 2 - 2 * ‖A u.u a‖ ^ 2 + (‖A u.u a‖ * 1) ^ 2 = _
    ring
  rw [← hw, ← frame hv w]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he := (eigen (wave_unit hv k) (wave_periodic hq k) ha).2
  dsimp only [w]
  rw [inner_sub_left, inner_smul_left, Complex.conj_conj, ← (rep u.phase).inner_U_right, he,
    inner_smul_right, ← sub_mul, norm_mul, mul_pow]

private lemma align_phase {u v : Sp p} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖u - c • v‖ ^ 2 ≤ 2 * (1 - ‖⟪u,v⟫_ℂ‖ ^ 2) := by
  let z := ⟪u,v⟫_ℂ
  let c := (Complex.exp (z.arg * Complex.I))⁻¹
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one]
  have he : c * ⟪u,v⟫_ℂ = (‖z‖ : ℂ) := by
    change (Complex.exp (z.arg * Complex.I))⁻¹ * z = _
    rw [inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _), mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have hz : ‖z‖ ≤ 1 := by
    simpa [hu,hv] using norm_inner_le_norm (𝕜 := ℂ) u v
  refine ⟨c,hc,?_⟩
  rw [norm_sub_sq (𝕜 := ℂ), hu, norm_smul, hc, hv, inner_smul_right, he]
  change 1 ^ 2 - 2 * ‖z‖ + (1 * 1) ^ 2 ≤ 2 * (1 - ‖z‖ ^ 2)
  nlinarith [norm_nonneg z]

private lemma error_lower_bound {x y x₀ y₀ a b : ℂ} {s : ℝ} (hs : 0 < s)
    (hgap : 4 * s ≤ ‖x - x₀‖ + ‖y - y₀‖)
    (hnear : ‖x₀ - a‖ ^ 2 + ‖y₀ - b‖ ^ 2 ≤ ‖x - a‖ ^ 2 + ‖y - b‖ ^ 2) :
    2 * s ^ 2 ≤ ‖x - a‖ ^ 2 + ‖y - b‖ ^ 2 := by
  have h (z w t : ℂ) : ‖z - w‖ ^ 2 ≤ 2 * (‖z - t‖ ^ 2 + ‖w - t‖ ^ 2) := by
    have ht := dist_triangle_right z w t
    simp only [dist_eq_norm] at ht
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans add_sq_le
  have hsq := (pow_le_pow_left₀ (by positivity) hgap 2).trans add_sq_le
  linarith only [hsq, h x x₀ a, h y y₀ b, hnear]

/-- The coefficient mass on repeated copies of the nearest line is bounded
by comparing with the frame coefficients of its own unit vector. -/
private lemma concentration (u : State T) (hc : T.Subperiod S) (hS : S.N = 1)
    (hl : ∀ i, √triBeta * ‖S.ω i‖ = 1)
    {v : Sp u.phase} (hv : ‖v‖ = 1) (hq : QuasiPeriodic S.ω v.fn)
    {a b : Label} (ha : T.ak a = S.ω 0) (hb : T.ak b = S.ω 1)
    {s : ℝ} (hs : 0 < s) (hmin : ∀ k : Label, k ≠ 0 → s ≤ √triBeta * ‖T.ak k‖) :
    ∃ i, 2 * s ^ 2 * (1 - ‖⟪u.u,wave v i⟫_ℂ‖ ^ 2) ≤ (1 - q u a) + (1 - q u b) := by
  have ha' : T.ak a = S.lat ![1,0] := by simpa [lat, clat] using ha
  have hb' : T.ak b = S.lat ![0,1] := by simpa [lat, clat] using hb
  let P (w : Sp u.phase) (k : Index T) := ‖⟪w,wave v k⟫_ℂ‖ ^ 2
  let f (k : Index T) := ‖A (wave v k) a - A u.u a‖ ^ 2 + ‖A (wave v k) b - A u.u b‖ ^ 2
  have hP (w : Sp u.phase) (hw : ‖w‖ = 1) : ∑ k, P w k = T.N := by
    dsimp only [P]
    rw [frame hv, hw, one_pow, mul_one]
  have hf : ∑ k, f k * P u.u k = T.N * ((1 - q u a) + (1 - q u b)) := by
    simp only [f, P, add_mul, Finset.sum_add_distrib, variance u hv hq ha',
      variance u hv hq hb', mul_add]
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f
    ⟨fun _ => ⟨0,T.N_pos⟩, Finset.mem_univ _⟩
  refine ⟨i,?_⟩
  have hterm (k : Index T) : 2 * s ^ 2 * P u.u k ≤
      2 * s ^ 2 * P u.u i * P (wave v i) k + f k * P u.u k := by
    by_cases hd : ∃ j, T.ak (boxZ k - boxZ i) = S.lat j
    · obtain ⟨j,hj⟩ := hd
      obtain ⟨c,hc',he⟩ := same_line hv hq hj
      have heq (w : Sp u.phase) : P w k = P w i := by
        dsimp only [P]
        rw [he, inner_smul_right, norm_mul, hc', one_mul]
      have hone : P (wave v i) i = 1 := by
        dsimp only [P]
        rw [inner_self_eq_one_of_norm_eq_one (wave_unit hv i), norm_one, one_pow]
      rw [heq, heq, hone, mul_one]
      exact le_add_of_nonneg_right (by unfold f P; positivity)
    · have hgap := separation hc hS hl hmin hd
      rw [← ha, ← hb, chord_eq hv hq ha' i k, chord_eq hv hq hb' i k] at hgap
      have he : 2 * s ^ 2 ≤ f k := error_lower_bound hs hgap (hi k (Finset.mem_univ k))
      exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by unfold P; positivity))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hterm k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf,
    hP u.u u.unit, hP _ (wave_unit hv i)] at hsum
  change 2 * s ^ 2 * (1 - P u.u i) ≤ _
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < T.N by exact_mod_cast T.N_pos)
  linarith only [hsum]

end JointDistance

open JointDistance in
/-- Near saturation at both triangular generators gives a nearby normalized
triangular wave with the original magnetic boundary phase. -/
theorem joint_distance {T : Torus} (u : State T) {r : ℂ} (hr : ‖r‖ = 1)
    (hc : T.Subperiod (triRot r hr)) (a b : Label) (ha : T.ak a = (triRot r hr).ω 0)
    (hb : T.ak b = (triRot r hr).ω 1) {s : ℝ} (hs : 0 < s)
    (hmin : ∀ k : Label, k ≠ 0 → s ≤ Real.sqrt triBeta * ‖T.ak k‖) :
    ∃ (v : Sp u.phase) (hv : ‖v‖ = 1), Triangular (State.mk u.phase v hv) ∧
      s^2 * ‖u.u - v‖^2 ≤ 100 * ((1 - q u a) + (1 - q u b)) := by
  obtain ⟨v,_,w,_,hv,_,he,_⟩ := hc.exists_one_flux (triRot_N r hr) u.phase
  have hq : QuasiPeriodic (triRot r hr).ω v.fn := he.symm ▸ w.quasi_periodic
  obtain ⟨i,hi⟩ := concentration u hc (triRot_N r hr) (generator_length hr)
    hv hq ha hb hs hmin
  obtain ⟨c,hc',hd⟩ := align_phase u.unit (wave_unit hv i)
  have hn : ‖c • wave v i‖ = 1 := by rw [norm_smul, hc', wave_unit hv i, mul_one]
  refine ⟨c • wave v i,hn,?_,?_⟩
  · have ht : Translated (State.mk u.phase v hv) (State.mk u.phase (c • wave v i) hn)
        (T.ak (boxZ i)) := ⟨c,hc',rfl⟩
    exact (ht.aligned (S := triRot r hr) ⟨hc,hq⟩).triangular
  · have h := mul_le_mul_of_nonneg_left hd (sq_nonneg s)
    linarith only [h,hi,(q_bounds u a).2,(q_bounds u b).2]


end
end Vortex
