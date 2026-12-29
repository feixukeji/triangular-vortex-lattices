import Vortex.Spectrum

/-!
# Coherent trial vectors

An evaluation vector on the finite-dimensional space of sections at the
origin plays the role of the periodized plane Gaussian. Polarizing the
pointwise Fourier series yields its exact magnetic amplitudes. The
Heisenberg trace then selects a single congruence class of the reciprocal
lattice.
-/

open SQ SQ.Torus MeasureTheory Set
open scoped Real ComplexConjugate InnerProductSpace

noncomputable section
namespace Vortex

variable {T : Torus} {p : T.Phase}

private def evalZero (p : T.Phase) : Sp p →ₗ[ℂ] ℂ where
  toFun u := u.fn 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma fourier_at_zero (u : Sp p) :
    HasSum (fun k : Label => (G (1/2) (sk T k) : ℂ) * ⟪u, (rep p).U k u⟫_ℂ)
      (conj (evalZero p u) * evalZero p u) := by
  have h := Gd_fourier u 0 0
  rw [← knEquiv.hasSum_iff]
  have he (k : Label) : G (1/2) (sk T k) = Real.exp (-(π * sk T k) / 2) := by
    rw [G]
    congr 1
    ring
  have he' : conj (evalZero p u) * evalZero p u = Gd u 0 0 := by
    change conj (u.fn 0) * u.fn 0 = _
    rw [mul_comm, Complex.mul_conj']
    simp [Gd]
  rw [he']
  refine h.congr_fun fun n => ?_
  simp only [he]
  simp [knEquiv, coef2_Gd, A_def]

private def polar (a b c d : ℂ) : ℂ := ((a - b - c) - Complex.I * (d - b - c)) / 2

private lemma polar_id (a b c d r : ℂ) :
    polar (r * (a + b + (c + d))) (r * a) (r * d)
        (r * (a + Complex.I * b + (-Complex.I * c + (-Complex.I * (Complex.I * d))))) =
      r * b := by
  unfold polar
  rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)]
  ring_nf
  simp [Complex.I_sq]
  ring


/-- Polarization at the origin, with no restriction on either section. -/
theorem mixed_fourier_at_zero (u v : Sp p) :
    HasSum (fun k : Label => (G (1/2) (sk T k) : ℂ) * ⟪u, (rep p).U k v⟫_ℂ)
      (conj (u.fn 0) * v.fn 0) := by
  have h := ((((fourier_at_zero (u + v)).sub (fourier_at_zero u)).sub (fourier_at_zero v)).sub
    ((((fourier_at_zero (u + Complex.I • v)).sub (fourier_at_zero u)).sub
      (fourier_at_zero v)).mul_left Complex.I)).div_const 2
  let x := evalZero p u
  let y := evalZero p v
  have he : polar (conj (evalZero p (u + v)) * evalZero p (u + v)) (conj x * x) (conj y * y)
      (conj (evalZero p (u + Complex.I • v)) * evalZero p (u + Complex.I • v)) = conj x * y := by
    have H := polar_id (conj x * x) (conj x * y) (conj y * x) (conj y * y) 1
    rw [← one_mul (conj x * y), ← H]
    simp only [map_add, map_smul, smul_eq_mul, map_mul, Complex.conj_I, x, y, polar]
    ring
  unfold polar at he
  rw [he] at h
  refine h.congr_fun fun k => ?_
  let U := (rep p).U k
  have H := polar_id ⟪u, U u⟫_ℂ ⟪u, U v⟫_ℂ ⟪v, U u⟫_ℂ ⟪v, U v⟫_ℂ (G (1/2) (sk T k) : ℂ)
  rw [← show _ = (G (1/2) (sk T k) : ℂ) * ⟪u, (rep p).U k v⟫_ℂ from H]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_I, U, polar]
  ring

/-- The Riesz representative of evaluation at the origin. -/
def coherent (p : T.Phase) : Sp p :=
  let b := stdOrthonormalBasis ℂ (Sp p)
  ∑ i, conj (evalZero p (b i)) • b i

lemma inner_coherent (v : Sp p) : ⟪coherent p, v⟫_ℂ = v.fn 0 := by
  let b := stdOrthonormalBasis ℂ (Sp p)
  have h := congrArg (evalZero p) (b.sum_repr' v)
  rw [map_sum] at h
  unfold coherent
  rw [sum_inner]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, map_smul, smul_eq_mul, starRingEnd_apply, starRingEnd_apply, star_star,
    mul_comm]

/-- The Fourier amplitude of the evaluation vector is a trace sum. -/
theorem coherent_trace (p : T.Phase) (k : Label) :
    HasSum (fun l : Label => (G (1/2) (sk T l) : ℂ) *
      (ph T.N (det2 l k) * LinearMap.trace ℂ (Sp p) ((rep p).U (l + k)))) (A (coherent p) k) := by
  let b := stdOrthonormalBasis ℂ (Sp p)
  let U := (rep p).U
  have h := hasSum_sum (s := Finset.univ)
    (f := fun i l => (G (1/2) (sk T l) : ℂ) * ⟪b i, U l (U k (b i))⟫_ℂ)
    (a := fun i => conj ((b i).fn 0) * (U k (b i)).fn 0)
    (fun i _ => mixed_fourier_at_zero (b i) (U k (b i)))
  have he : A (coherent p) k = ∑ i, conj ((b i).fn 0) * (U k (b i)).fn 0 := by
    rw [A_def, inner_coherent]
    change evalZero p (U k (∑ i, conj (evalZero p (b i)) • b i)) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  rw [he]
  refine h.congr_fun fun l => ?_
  rw [LinearMap.trace_eq_sum_inner _ b, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold U
  rw [(rep p).U_mul, inner_smul_right]

/-- The central translations act as scalars. -/
lemma trace_central (p : T.Phase) (m : Label) :
    LinearMap.trace ℂ (Sp p) ((rep p).U ((T.N : ℤ) • m)) =
      p.χ m * Module.finrank ℂ (Sp p) := by
  have h : (rep p).U ((T.N : ℤ) • m) = p.χ m • LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change magTrans (T.ak ((T.N : ℤ) • m)) v.fn = p.χ m • v.fn
    rw [T.ak_smul_N]
    exact (v : T.V p.χ).2.2 m
  rw [h, map_smul, LinearMap.trace_id, smul_eq_mul]

lemma trace_eq_zero_of_noncentral (p : T.Phase) (l : Label)
    (h : ∀ m : Label, (T.N : ℤ) • m ≠ l) :
    LinearMap.trace ℂ (Sp p) ((rep p).U l) = 0 := by
  by_cases h₀ : (T.N : ℤ) ∣ l 0
  · by_cases h₁ : (T.N : ℤ) ∣ l 1
    · obtain ⟨a, ha⟩ := h₀
      obtain ⟨b, hb⟩ := h₁
      apply False.elim
      apply h ![a, b]
      funext i
      fin_cases i <;> simp [ha, hb]
    · exact (rep p).trace_U_eq_zero T.N_pos ![1,0] (by simpa [det2])
  · exact (rep p).trace_U_eq_zero T.N_pos ![0,1] (by simpa [det2])

/-- The central coset in the trace sum. -/
def centralShift (T : Torus) (k m : Label) : Label := (T.N : ℤ) • m - k

lemma centralShift_injective (T : Torus) (k : Label) : Function.Injective (centralShift T k) := by
  intro m n h
  have he := sub_left_inj.mp h
  funext i
  have hN : (T.N : ℤ) ≠ 0 := by exact_mod_cast T.N_pos.ne'
  exact mul_left_cancel₀ hN (by simpa using congrFun he i)

/-- The complex coefficients in the periodization all have unit modulus. -/
def coherentPhase (p : T.Phase) (k m : Label) : ℂ :=
  ph T.N (det2 (centralShift T k m) k) * p.χ m

lemma norm_coherentPhase (p : T.Phase) (k m : Label) : ‖coherentPhase p k m‖ = 1 := by
  rw [coherentPhase, norm_mul, norm_ph, p.norm, one_mul]

lemma coherentPhase_zero (p : T.Phase) (k : Label) : coherentPhase p k 0 = 1 := by
  have he : p.χ 0 = 1 := by
    have h := p.cocycle 0 0
    have h0 : p.χ 0 ≠ 0 := norm_pos_iff.mp (by rw [p.norm]; exact one_pos)
    apply mul_right_cancel₀ h0
    simpa [det2, ph_zero] using h
  have hdet : det2 (centralShift T k 0) k = 0 := by
    simp [centralShift, det2]
    ring
  rw [coherentPhase, hdet, ph_zero, he, one_mul]

/-- Exact periodization formula. The shifted norm is
`‖T.lat m - T.ak k‖`; no limiting argument enters the identity. -/
theorem coherent_periodization (p : T.Phase) (k : Label) :
    HasSum (fun m : Label => ((G (1/2) (‖T.lat m - T.ak k‖ ^ 2) : ℝ) : ℂ) *
      (coherentPhase p k m * Module.finrank ℂ (Sp p))) (A (coherent p) k) := by
  have h := coherent_trace p k
  have hz (l : Label) (hl : l ∉ Set.range (centralShift T k)) :
      LinearMap.trace ℂ (Sp p) ((rep p).U (l + k)) = 0 := by
    apply trace_eq_zero_of_noncentral
    intro m e
    exact hl ⟨m, by rw [centralShift, e, add_sub_cancel_right]⟩
  have h' := ((centralShift_injective T k).hasSum_iff (f := fun l : Label =>
    (G (1/2) (sk T l) : ℂ) *
      (ph T.N (det2 l k) * LinearMap.trace ℂ (Sp p) ((rep p).U (l + k))))
    (fun l hl => by rw [hz l hl, mul_zero, mul_zero])).mpr h
  refine h'.congr_fun fun m => ?_
  have hsk : sk T (centralShift T k m) = ‖T.lat m - T.ak k‖ ^ 2 := by
    have hneg : T.ak (-k) = -T.ak k := by rw [ak, lat_neg, neg_div, ak]
    rw [sk, centralShift, sub_eq_add_neg, T.ak_add, T.ak_smul_N, hneg, ← sub_eq_add_neg]
  have he : centralShift T k m + k = (T.N : ℤ) • m := sub_add_cancel _ _
  rw [Function.comp_apply, hsk, he, trace_central, coherentPhase, mul_assoc (ph _ _)]

end Vortex
end
