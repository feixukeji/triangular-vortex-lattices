import SQ.A.LLL

/-!
# Cell averages and Fourier modes for nested period lattices

A function periodic on `S` is also periodic on a larger cell `T` when the
period lattice of `T` is contained in that of `S`. Averaging the same function
over both cells and applying Fubini shows equality of their means. Magnetic
Fourier modes indexed by `T.ak` outside the smaller reciprocal lattice vanish.
-/

open MeasureTheory Set Complex
open scoped Real ComplexConjugate

namespace SQ.Torus

noncomputable section

/-- Lattice inclusion `Λ(T) ⊆ Λ(S)`. Thus `T` is the larger period cell. -/
def Subperiod (T S : Torus) : Prop := ∀ k, ∃ j, T.lat k = S.lat j

variable {T S : Torus}

lemma Subperiod.refl (T : Torus) : T.Subperiod T := fun k => ⟨k, rfl⟩

lemma Subperiod.periodic (h : T.Subperiod S) {F : ℂ → ℂ}
    (hp : ∀ j z, F (z - S.lat j) = F z) : ∀ k z, F (z - T.lat k) = F z := by
  intro k z
  obtain ⟨j, hj⟩ := h k
  rw [hj, hp]

lemma Subperiod.quasiPeriodic (h : T.Subperiod S) {u : ℂ → ℂ}
    (hu : QuasiPeriodic S.ω u) : QuasiPeriodic T.ω u := by
  intro k
  obtain ⟨j, hj⟩ := h k
  unfold lat at hj
  rw [hj]
  exact hu j

private def box : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1

private def point (T : Torus) (x : ℝ × ℝ) : ℂ :=
  (x.1 : ℂ) * T.ω 0 + (x.2 : ℂ) * T.ω 1

private lemma continuous_point (T : Torus) : Continuous T.point := by
  unfold point
  fun_prop

private lemma avg_integral {F : ℂ → ℂ} (T : Torus) (hF : Continuous F) :
    T.avg F = ∫ x in box, F (T.point x) := by
  unfold avg
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [box, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod]
  · rfl
  rw [Measure.prod_restrict]
  exact ((hF.comp T.continuous_point).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma avg_const_box (c : ℂ) (S : Torus) : (∫ _x in box, c) = c := by
  have h := S.avg_integral (F := fun _ => c) continuous_const
  rw [← h]
  simp [avg]

lemma Subperiod.avg_eq (h : T.Subperiod S) {F : ℂ → ℂ} (hc : Continuous F)
    (hp : ∀ j z, F (z - S.lat j) = F z) : T.avg F = S.avg F := by
  have h₁ : ∀ x, (∫ y in box, F (T.point y + S.point x)) = T.avg F := by
    intro x
    rw [← avg_integral T (F := fun z => F (z + S.point x)) (hc.comp (by fun_prop))]
    exact avg_translate (h.periodic hp) _
  have h₂ : ∀ y, (∫ x in box, F (T.point y + S.point x)) = S.avg F := by
    intro y
    simp_rw [add_comm (T.point y)]
    rw [← avg_integral S (F := fun z => F (z + T.point y)) (hc.comp (by fun_prop))]
    exact avg_translate hp _
  have hi : Integrable (Function.uncurry (fun x y => F (T.point y + S.point x)))
      ((volume.restrict box).prod (volume.restrict box)) := by
    rw [Measure.prod_restrict]
    have hC : Continuous (Function.uncurry (fun x y => F (T.point y + S.point x))) :=
      hc.comp ((T.continuous_point.comp continuous_snd).add
        (S.continuous_point.comp continuous_fst))
    have hsub : box ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    exact (hC.continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))).mono_set
        (Set.prod_mono hsub hsub)
  have he := integral_integral_swap hi
  simpa only [h₁, h₂, fun c => avg_const_box c T] using he

lemma Subperiod.cellAvg_eq (h : T.Subperiod S) {f : ℂ → ℝ} (hc : Continuous f)
    (hp : ∀ j z, f (z - S.lat j) = f z) : cellAvg T.ω f = cellAvg S.ω f := by
  apply Complex.ofReal_injective
  rw [← avg_ofReal (T := T), ← avg_ofReal (T := S)]
  exact h.avg_eq (Complex.continuous_ofReal.comp hc) (fun j z => congrArg Complex.ofReal (hp j z))

/-- The symplectic character of displacement `a` with the sign in the Toeplitz identity. -/
def mode (a z : ℂ) : ℂ := Complex.exp (2 * π * I * (crs a z : ℂ))

lemma mode_add (a z w : ℂ) : mode a (z + w) = mode a z * mode a w := by
  rw [mode, crs_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

lemma mode_sub (a z w : ℂ) : mode a (z - w) = mode a z / mode a w := by
  have he : crs a (z - w) = crs a z - crs a w := by simp [crs, mul_sub]
  rw [mode, he, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
  rfl

lemma mode_lat (T : Torus) (k j : Fin 2 → ℤ) : mode (T.ak k) (T.lat j) = 1 := by
  rw [mode, crs_antisymm (T.lat j), T.crs_lat_ak,
    show 2 * π * I * ((-(det2 j k : ℝ) : ℝ) : ℂ) =
      ((-det2 j k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

private lemma mode_integer {a z : ℂ} (h : mode a z = 1) : ∃ m : ℤ, crs a z = m := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨m, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
  rw [hm, mul_comm]

lemma forall_mode_lat_iff (S : Torus) (a : ℂ) :
    (∀ j, mode a (S.lat j) = 1) ↔ ∃ k, a = S.ak k := by
  constructor
  · intro h
    have hm := h ![0, 1]
    have hn := h ![1, 0]
    simp [lat, clat] at hm hn
    obtain ⟨m, hm⟩ := mode_integer hm
    obtain ⟨n, hn⟩ := mode_integer hn
    obtain ⟨x, y, hx⟩ := S.coords a
    have h0 := crs_comb x y 0 1 (S.ω 0) (S.ω 1)
    have h1 := crs_comb x y 1 0 (S.ω 0) (S.ω 1)
    simp only [← hx, S.area, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_mul,
      add_zero, zero_add, mul_zero, mul_one, sub_zero, zero_sub, hm, hn] at h0 h1
    refine ⟨![m, -n], ?_⟩
    change a = ((m : ℂ) * S.ω 0 + ((-n : ℤ) : ℂ) * S.ω 1) / S.N
    have Hx : (m : ℂ) = x * (S.N : ℂ) := by exact_mod_cast h0
    have Hy : (n : ℂ) = -y * (S.N : ℂ) := by exact_mod_cast h1
    rw [hx, Int.cast_neg, Hx, Hy, eq_div_iff S.N_ne]
    ring
  · rintro ⟨k, rfl⟩ j
    exact S.mode_lat k j

lemma Subperiod.ak (h : T.Subperiod S) (j : Fin 2 → ℤ) : ∃ k, S.ak j = T.ak k := by
  apply (T.forall_mode_lat_iff _).mp
  intro l
  obtain ⟨n, hn⟩ := h l
  rw [hn, mode_lat]

lemma Subperiod.mode_eq (h : T.Subperiod S) {F : ℂ → ℂ} (hc : Continuous F)
    (hp : ∀ j z, F (z - S.lat j) = F z) (j : Fin 2 → ℤ) :
    T.avg (fun z => F z * mode (S.ak j) z) = S.avg (fun z => F z * mode (S.ak j) z) := by
  refine h.avg_eq (hc.mul ?_) (fun n z => ?_)
  · unfold mode crs
    fun_prop
  · rw [hp, mode_sub, mode_lat, div_one]

lemma Subperiod.mode_zero (h : T.Subperiod S) {F : ℂ → ℂ}
    (hp : ∀ j z, F (z - S.lat j) = F z) (k : Fin 2 → ℤ) (hk : ¬ ∃ j, T.ak k = S.ak j) :
    T.avg (fun z => F z * mode (T.ak k) z) = 0 := by
  by_contra hne
  apply hk
  apply (S.forall_mode_lat_iff _).mp
  intro j
  let G (z : ℂ) := F z * mode (T.ak k) z
  have hG : ∀ l z, G (z - T.lat l) = G z := by
    intro l z
    unfold G
    rw [h.periodic hp, mode_sub, mode_lat, div_one]
  have he : (fun z => G (z + S.lat j)) = fun z => mode (T.ak k) (S.lat j) * G z := by
    funext z
    have he := hp j (z + S.lat j)
    rw [add_sub_cancel_right] at he
    unfold G
    rw [← he, mode_add]
    ring
  apply mul_right_cancel₀ hne
  change mode (T.ak k) (S.lat j) * T.avg G = 1 * T.avg G
  rw [one_mul, ← avg_const_mul, ← he, avg_translate hG]

end
end SQ.Torus
