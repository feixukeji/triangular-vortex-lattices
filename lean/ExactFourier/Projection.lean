import SQ.A.Heisenberg
import Mathlib.Tactic.Module

/-!
# A rank-one argument for a union of two lines

If every nonzero Weyl coefficient of a pure state commutes with at least one
of two translations, the difference of the projector and its first translate
commutes with the second translation. Unless one translation fixes the ray,
this forces an invariant plane. On that plane the scalar commutator squares
to one, and commutation itself contradicts the projector identity.
-/

open scoped ComplexConjugate InnerProductSpace

namespace SQ.HeisRep
noncomputable section

set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def diffProj (u v : E) : E →ₗ[ℂ] E :=
  (innerₛₗ ℂ u).smulRight u - (innerₛₗ ℂ v).smulRight v

private lemma diffProj_apply (u v w : E) :
    diffProj u v w = ⟪u,w⟫_ℂ • u - ⟪v,w⟫_ℂ • v := rfl

private lemma inner_unit {u : E} (hu : ‖u‖ = 1) : ⟪u,u⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hu]
  simp

private lemma diffProj_inv {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : ‖⟪u,v⟫_ℂ‖ ^ 2 ≠ 1) {Y : E →ₗ[ℂ] E}
    (hc : ∀ w, diffProj u v (Y w) = Y (diffProj u v w)) :
    ∃ a b : ℂ, Y u = a • u + b • v := by
  let d : ℂ := 1 - ⟪v,u⟫_ℂ * ⟪u,v⟫_ℂ
  have hd : d ≠ 0 := by
    rw [show d = 1 - (‖⟪u,v⟫_ℂ‖ : ℂ) ^ 2 by
      unfold d
      rw [← inner_conj_symm v u, Complex.conj_mul']]
    exact sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have he : diffProj u v (diffProj u v u) = d • u := by
    rw [diffProj_apply u v u, inner_unit hu, one_smul, map_sub, map_smul,
      diffProj_apply, diffProj_apply, inner_unit hu, inner_unit hv]
    unfold d
    module
  let w := Y (diffProj u v u)
  have hw : diffProj u v w = d • Y u := by
    unfold w
    rw [hc, he, map_smul]
  refine ⟨d⁻¹ * ⟪u,w⟫_ℂ, -(d⁻¹ * ⟪v,w⟫_ℂ), ?_⟩
  calc
    Y u = d⁻¹ • diffProj u v w := by rw [hw, inv_smul_smul₀ hd]
    _ = _ := by rw [diffProj_apply]; module

private lemma no_scalar {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : ‖⟪u,v⟫_ℂ‖ ^ 2 ≠ 1) (a : ℂ) : v ≠ a • u := by
  intro h
  apply hne
  rw [h, inner_smul_right, inner_unit hu, mul_one]
  rw [h, norm_smul, hu, mul_one] at hv
  rw [hv, one_pow]

private lemma coeff_zero {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : ‖⟪u,v⟫_ℂ‖ ^ 2 ≠ 1) {a b : ℂ} (h : a • u + b • v = 0) : a = 0 := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero] at h
    exact (smul_eq_zero.mp h).resolve_right (by intro e; simp [e] at hu)
  have he : b • v = (-a) • u := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h
  exact False.elim (no_scalar hu hv hne (b⁻¹ * (-a))
    (by rw [mul_smul, ← he, inv_smul_smul₀ hb]))

/-- Commutation on an invariant plane forces the square of the phase to be one. -/
private lemma plane_phase {X Y : E →ₗ[ℂ] E} {u : E} {ζ : ℂ}
    (hu : ‖u‖ = 1) (hX : Function.Injective X) (hY : Function.Injective Y)
    (hv : ‖X u‖ = 1) (hne : ‖⟪u,X u⟫_ℂ‖ ^ 2 ≠ 1)
    (hζ : ζ ≠ 0) (hcomm : ∀ w, Y (X w) = ζ • X (Y w))
    {a b c d : ℂ} (hb : b ≠ 0)
    (hy : Y u = a • u + b • X u) (hyx : Y (X u) = c • u + d • X u) :
    ζ ^ 2 = 1 := by
  let s := (ζ * b)⁻¹ * c
  let t := (ζ * b)⁻¹ * (d - ζ * a)
  have hx : X (X u) = s • u + t • X u := by
    have he : (ζ * b) • X (X u) = c • u + (d - ζ * a) • X u := by
      calc
        _ = Y (X u) - (ζ * a) • X u := by
          rw [hcomm, hy, map_add, map_smul, map_smul]
          module
        _ = _ := by rw [hyx]; module
    unfold s t
    rw [mul_smul, mul_smul, ← smul_add, ← he, inv_smul_smul₀ (mul_ne_zero hζ hb)]
  have hs : s ≠ 0 := by
    intro h
    rw [h, zero_smul, zero_add, ← map_smul] at hx
    exact no_scalar hu hv hne _ (hX hx)
  have hx' : X (X (Y u)) = s • Y u + t • X (Y u) := by
    rw [hy, map_add X, map_smul, map_smul, map_add X, map_smul, map_smul]
    have hxx := congrArg X hx
    rw [map_add, map_smul, map_smul] at hxx
    rw [hxx, hx]
    module
  have he : (s * (ζ ^ 2 - 1)) • u + (t * (ζ - 1)) • X u = 0 := by
    apply hY
    rw [map_zero, map_add, map_smul, map_smul, hcomm]
    have hyy := congrArg Y hx
    rw [hcomm, hcomm, map_smul, map_add, map_smul, map_smul, hcomm, hx'] at hyy
    calc
      _ = (ζ • (ζ • (s • Y u + t • X (Y u)))) -
          (s • Y u + t • (ζ • X (Y u))) := by module
      _ = 0 := sub_eq_zero.mpr hyy
  exact sub_eq_zero.mp ((mul_eq_zero.mp (coeff_zero hu hv hne he)).resolve_left hs)

private lemma commuting_contradiction {X Y : E →ₗ[ℂ] E} {u : E}
    (hu : ‖u‖ = 1) (hne : ‖⟪u,X u⟫_ℂ‖ ^ 2 ≠ 1)
    (hinner : ∀ z w, ⟪X z,X w⟫_ℂ = ⟪z,w⟫_ℂ)
    (hcomm : ∀ w, Y (X w) = X (Y w))
    {a b : ℂ} (hb : b ≠ 0) (hy : Y u = a • u + b • X u)
    (hc : ∀ w, diffProj u (X u) (Y w) = Y (diffProj u (X u) w)) : False := by
  have hy' : Y (diffProj u (X u) u) =
      a • diffProj u (X u) u + b • X (diffProj u (X u) u) := by
    rw [diffProj_apply, map_sub, map_smul, map_smul, hcomm, hy,
      map_sub, map_smul, map_smul, map_add, map_smul, map_smul]
    module
  have he := hc u
  rw [hy', hy, map_add, map_smul, map_smul, add_right_inj] at he
  have he' := smul_right_injective _ hb he
  have hh := congrArg (fun w => ⟪X u,w⟫_ℂ) he'
  simp only [hinner, diffProj_apply, inner_sub_right, inner_smul_right, inner_unit hu] at hh
  have ht : ⟪X u,u⟫_ℂ * ⟪u,X u⟫_ℂ = 1 := by linear_combination hh / 2
  rw [← inner_conj_symm (X u) u, Complex.conj_mul'] at ht
  exact hne (by exact_mod_cast ht)

private theorem two_translations {X Y : E →ₗ[ℂ] E} {u : E} {ζ : ℂ}
    (hu : ‖u‖ = 1) (hX : ∀ z w, ⟪X z,X w⟫_ℂ = ⟪z,w⟫_ℂ)
    (hnX : ∀ z, ‖X z‖ = ‖z‖) (hnY : ∀ z, ‖Y z‖ = ‖z‖)
    (hζ : ζ ≠ 0) (hodd : ζ ^ 2 = 1 → ζ = 1)
    (hcomm : ∀ w, Y (X w) = ζ • X (Y w))
    (hc : ∀ w, diffProj u (X u) (Y w) = Y (diffProj u (X u) w)) :
    ‖⟪u,X u⟫_ℂ‖ ^ 2 = 1 ∨ ‖⟪u,Y u⟫_ℂ‖ ^ 2 = 1 := by
  by_contra! h
  have hv := (hnX u).trans hu
  obtain ⟨a,b,hy⟩ := diffProj_inv hu hv h.1 hc
  have hb : b ≠ 0 := by
    intro e
    rw [e, zero_smul, add_zero] at hy
    exact no_scalar hu ((hnY u).trans hu) h.2 a hy
  have hne : ‖⟪X u,u⟫_ℂ‖ ^ 2 ≠ 1 := by
    rw [← inner_conj_symm (X u) u, RCLike.norm_conj]
    exact h.1
  have hc' : ∀ w, diffProj (X u) u (Y w) = Y (diffProj (X u) u w) := by
    intro w
    have hh := congrArg Neg.neg (hc w)
    simp only [diffProj_apply, ← map_neg, neg_sub] at hh
    exact hh
  obtain ⟨d,c,hyx⟩ := diffProj_inv hv hu hne hc'
  rw [add_comm] at hyx
  have hinj {A : E →ₗ[ℂ] E} (hn : ∀ z, ‖A z‖ = ‖z‖) : Function.Injective A := by
    intro v w he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hn, map_sub, he, sub_self, norm_zero]
  have he := hodd (plane_phase hu (hinj hnX) (hinj hnY) hv h.1 hζ hcomm hb hy hyx)
  simp only [he, one_smul] at hcomm
  exact commuting_contradiction hu h.1 hX hcomm hb hy hc

variable {N : ℕ} [FiniteDimensional ℂ E] (R : HeisRep N E)

private lemma commutes_diffProj (hN : 0 < N) (hdim : Module.finrank ℂ E ≤ N)
    {x y : Fin 2 → ℤ} {u : E}
    (h : ∀ k, 0 < ‖⟪u, R.U k u⟫_ℂ‖ ^ 2 →
      (N : ℤ) ∣ det2 k x ∨ (N : ℤ) ∣ det2 k y) (v : E) :
    diffProj u (R.U x u) (R.U y v) = R.U y (diffProj u (R.U x u) v) := by
  let D := diffProj u (R.U x u)
  let C (k : Fin 2 → ℤ) := conj ⟪u,R.U k u⟫_ℂ - conj ⟪R.U x u,R.U k (R.U x u)⟫_ℂ
  have he (w z : E) : (N : ℂ) * ⟪w,D z⟫_ℂ =
      ∑ k : Fin 2 → Fin N, ⟪w,R.U (boxZ k) z⟫_ℂ * C (boxZ k) := by
    unfold D C
    simp only [mul_sub, Finset.sum_sub_distrib, R.completeness hN hdim, diffProj_apply,
      inner_sub_right, inner_smul_right]
    ring
  apply ext_inner_left ℂ
  intro w
  apply mul_left_cancel₀ (show (N : ℂ) ≠ 0 by exact_mod_cast hN.ne')
  change (N : ℂ) * ⟪w,D (R.U y v)⟫_ℂ = (N : ℂ) * ⟪w,R.U y (D v)⟫_ℂ
  rw [R.inner_U_right, he, he]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hy : (N : ℤ) ∣ det2 (boxZ k) y
  · rw [← R.inner_U_right, R.U_comm (boxZ k) y, (ph_two_mul_eq_one hN _).mpr hy, one_smul]
  have hz : C (boxZ k) = 0 := by
    unfold C
    rw [R.U_comm (boxZ k) x, inner_smul_right, R.inner_U]
    by_cases hn : ⟪u,R.U (boxZ k) u⟫_ℂ = 0
    · rw [hn, mul_zero, sub_self]
    have hx := (h _ (pow_pos (norm_pos_iff.mpr hn) _)).resolve_right hy
    rw [(ph_two_mul_eq_one hN _).mpr hx, one_mul, sub_self]
  rw [hz, mul_zero, mul_zero]

/-- A pure state supported on two commutator kernels must be a common
eigenvector up to phase for at least one of the two displacements, provided
the commutator cannot equal minus one. -/
theorem two_kernels (hN : 0 < N) (hdim : Module.finrank ℂ E ≤ N)
    {x y : Fin 2 → ℤ} {u : E} (hu : ‖u‖ = 1)
    (hodd : (N : ℤ) ∣ 2 * det2 y x → (N : ℤ) ∣ det2 y x)
    (h : ∀ k, 0 < ‖⟪u, R.U k u⟫_ℂ‖ ^ 2 →
      (N : ℤ) ∣ det2 k x ∨ (N : ℤ) ∣ det2 k y) :
    ‖⟪u, R.U x u⟫_ℂ‖ ^ 2 = 1 ∨ ‖⟪u, R.U y u⟫_ℂ‖ ^ 2 = 1 := by
  refine two_translations hu (R.inner_U x) (R.norm_U x) (R.norm_U y)
    (ph_ne_zero N (2 * det2 y x)) ?_ (R.U_comm y x)
    (R.commutes_diffProj hN hdim h)
  intro he
  rw [sq, ← ph_add, ← two_mul] at he
  exact (ph_two_mul_eq_one hN _).mpr (hodd ((ph_two_mul_eq_one hN _).mp he))

end
end SQ.HeisRep
