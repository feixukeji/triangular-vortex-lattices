import ExactEnergy.Multi
import ExactFourier.Triangle

/-!
# One-generator eigenbasis

The one-flux subperiod obtained by dividing the first period by the
flux gives an eigenstate. Its translates in the second direction give a
basis. Matrix coefficients can only connect rows with the prescribed
difference of indices. This is useful for both sharp endpoints.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate InnerProductSpace
noncomputable section
namespace Vortex

variable {T : Torus} {p : T.Phase}

private lemma exists_row_unit (p : T.Phase) :
    ∃ u : Sp p, ‖u‖ = 1 ∧
      ∀ j : ℤ, ∃ c : ℂ, ‖c‖ = 1 ∧ (rep p).U ![j,0] u = c • u := by
  have ha : crs (T.ω 0 / T.N) (T.ω 1) = 1 := by
    simpa [T.area, T.N_neR] using crs_div_nat (T.ω 0) (T.ω 1) T.N 1
  let S := unitTorus _ _ ha
  have hs : T.Subperiod S := by
    intro k
    refine ⟨![T.N * k 0,k 1], ?_⟩
    rw [lat, lat, clat, clat, show S = _ from rfl, unitTorus_zero, unitTorus_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    have hn := T.N_ne
    field_simp
  obtain ⟨u, q, v, _, hu, _, he, _⟩ := hs.exists_one_flux rfl p
  refine ⟨u,hu, fun j => ⟨q.χ ![j,0],q.norm _,?_⟩⟩
  have heq : T.ak ![j,0] = S.lat ![j,0] := by
    simp [ak, lat, clat, S, unitTorus_zero]
    ring
  apply Subtype.ext
  change magTrans (T.ak ![j,0]) u.fn = q.χ ![j,0] • u.fn
  rw [he,heq]
  exact (v : S.V q.χ).2.2 _

private lemma row_unit_A {u : Sp p} (hu : ‖u‖ = 1)
    (h : ∀ j : ℤ, ∃ c : ℂ, ‖c‖ = 1 ∧ (rep p).U ![j,0] u = c • u)
    (k : Label) (hk : k 1 = 0) :
    ‖A u k‖ = 1 := by
  have he : k = ![k 0,0] := by
    funext i
    fin_cases i <;> simp [hk]
  obtain ⟨c,hc,hec⟩ := h (k 0)
  rw [A_def, he, hec, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
  simp [hc]

private lemma row_unit_zero {u : Sp p}
    (h : ∀ j : ℤ, ∃ c : ℂ, ‖c‖ = 1 ∧ (rep p).U ![j,0] u = c • u)
    (k : Label) (hk : ¬ (T.N : ℤ) ∣ k 1) : A u k = 0 := by
  obtain ⟨c,hc,he⟩ := h 1
  have H := (rep p).inner_U ![1,0] u ((rep p).U k u)
  rw [(rep p).U_comm, he, map_smul, inner_smul_left, inner_smul_right,
    inner_smul_right, mul_left_comm (conj c), ← mul_assoc (conj c), Complex.conj_mul', hc] at H
  simp only [Complex.ofReal_one, one_pow, one_mul] at H
  by_contra hn
  apply hk
  have hh := (ph_two_mul_eq_one T.N_pos (det2 ![1,0] k)).mp
    (mul_right_cancel₀ hn (H.trans (one_mul _).symm))
  simpa [det2] using hh

private def orbitVector (u : Sp p) (i : Fin T.N) : Sp p := (rep p).U ![0,(i.val:ℤ)] u

private lemma norm_orbit_coeff (u : Sp p) (i j : Fin T.N) (k : Label) :
    ‖⟪orbitVector u i, (rep p).U k (orbitVector u j)⟫_ℂ‖ =
      ‖A u (-![0,(i.val:ℤ)] + (k + ![0,(j.val:ℤ)]))‖ := by
  rw [orbitVector, orbitVector, ← (rep p).inner_U (-![0,(i.val:ℤ)]),
    (rep p).U_neg_U, (rep p).U_mul k, map_smul, (rep p).U_mul, inner_smul_right,
    inner_smul_right, norm_mul, norm_mul, norm_ph, norm_ph, one_mul, one_mul, A_def]

/-- A basis with the exact matrix support required for the two examples.
The statements include the norm on the row without any wraparound. -/
theorem exists_orbit_basis (p : T.Phase) :
    ∃ e : OrthonormalBasis (Fin T.N) ℂ (Sp p), ∀ (i j : Fin T.N) (k : Label),
      (k 1 + j.val = (i.val : ℤ) → ‖⟪e i, (rep p).U k (e j)⟫_ℂ‖ = 1) ∧
      (¬ (T.N : ℤ) ∣ (k 1 + j.val - i.val) → ⟪e i, (rep p).U k (e j)⟫_ℂ = 0) := by
  obtain ⟨u,hu,h⟩ := exists_row_unit p
  have hm (i j : Fin T.N) (k : Label) :
      (k 1 + j.val = (i.val : ℤ) →
        ‖⟪orbitVector u i, (rep p).U k (orbitVector u j)⟫_ℂ‖ = 1) ∧
      (¬ (T.N : ℤ) ∣ (k 1 + j.val - i.val) →
        ⟪orbitVector u i, (rep p).U k (orbitVector u j)⟫_ℂ = 0) := by
    constructor
    · intro hk
      rw [norm_orbit_coeff]
      apply row_unit_A hu h
      simp only [Pi.add_apply, Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hk, neg_add_cancel]
    · intro hk
      rw [← norm_eq_zero, norm_orbit_coeff, norm_eq_zero]
      apply row_unit_zero h
      simp only [Pi.add_apply, Pi.neg_apply, Matrix.cons_val_one]
      rw [add_comm, ← sub_eq_add_neg]
      exact hk
  have hon : Orthonormal ℂ (orbitVector u) := by
    refine ⟨fun i => ((rep p).norm_U _ _).trans hu, fun i j hij => ?_⟩
    have hn : ¬ (T.N : ℤ) ∣ ((0 : Label) 1 + j.val - i.val) := by
      intro hd
      simp only [Pi.zero_apply, zero_add] at hd
      have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      exact hij (Fin.ext (by omega))
    simpa only [(rep p).U_zero] using (hm i j 0).2 hn
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, finrank_sp])
  refine ⟨OrthonormalBasis.mk hon hsp.ge, ?_⟩
  simpa only [OrthonormalBasis.coe_mk] using hm

/-- Orthogonal plus and minus superpositions cancel both diagonal terms. -/
theorem exists_interference_pair (u v : Sp p) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : ⟪u,v⟫_ℂ = 0) :
    ∃ x y : State T, ∀ k : Label, A x.u k - A y.u k =
      ⟪u, (rep p).U k v⟫_ℂ + ⟪v, (rep p).U k u⟫_ℂ := by
  let d : ℂ := (↑(√2) : ℂ)⁻¹
  have hd : ‖d‖ ^ 2 = 1 / 2 := by
    rw [show d = _ from rfl, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (by norm_num), one_div]
  have hx : ‖d • (u + v)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_smul, mul_pow, hd, norm_add_sq (𝕜 := ℂ), h, hu, hv]
    norm_num
  have hy : ‖d • (u - v)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_smul, mul_pow, hd, norm_sub_sq (𝕜 := ℂ), h, hu, hv]
    norm_num
  refine ⟨⟨p,_,hx⟩, ⟨p,_,hy⟩, fun k => ?_⟩
  change A (d • (u + v)) k - A (d • (u - v)) k = _
  have hc : conj d * d = 1 / 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, hd]
    push_cast
    rfl
  simp only [A_def, map_smul, inner_smul_left, inner_smul_right,
    map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  linear_combination (2 * (⟪u, (rep p).U k v⟫_ℂ + ⟪v, (rep p).U k u⟫_ℂ)) * hc

/-- The difference has zero spectrum on the central row and has unit
power on every mode of the next row. -/
theorem exists_row_pair (p : T.Phase) (hN : 2 < T.N) :
    ∃ x y : State T, ∀ k : Label,
      (k 1 = 0 → pairPower x y k = 0) ∧ (k 1 = 1 → pairPower x y k = 1) := by
  obtain ⟨e,he⟩ := exists_orbit_basis p
  let i : Fin T.N := ⟨0,by omega⟩
  let j : Fin T.N := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  obtain ⟨x,y,hxy⟩ := exists_interference_pair (e i) (e j) (e.orthonormal.norm_eq_one i)
    (e.orthonormal.norm_eq_one j) (e.orthonormal.2 hij)
  refine ⟨x,y,fun k => ?_⟩
  have hn (z : ℤ) (hz : z ≠ 0) (hz' : -2 ≤ z ∧ z ≤ 2) : ¬ (T.N : ℤ) ∣ z :=
    fun hd => hz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
  constructor
  · intro hk
    rw [pairPower, hxy, (he i j k).2 (hn _ (by simp [i,j,hk]) (by norm_num [i,j,hk])),
      (he j i k).2 (hn _ (by simp [i,j,hk]) (by norm_num [i,j,hk]))]
    simp
  · intro hk
    rw [pairPower, hxy, (he i j k).2 (hn _ (by norm_num [i,j,hk]) (by norm_num [i,j,hk])),
      zero_add, (he j i k).1 (by simp [i,j,hk]), one_pow]

end Vortex
end
