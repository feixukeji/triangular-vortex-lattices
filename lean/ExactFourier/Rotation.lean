import ExactFourier.Liouville

/-! # Rotated cells and the converse from the simple zero divisor -/

open Complex
open scoped Real ComplexConjugate

namespace SQ

noncomputable section

lemma crs_rotate (r : ℂ) (hr : ‖r‖ = 1) (z w : ℂ) : crs (r * z) (r * w) = crs z w := by
  have he : conj r * r = 1 := by rw [Complex.conj_mul', hr]; simp
  rw [crs, map_mul, mul_mul_mul_comm, he, one_mul]
  rfl

/-- The unit-area triangular torus rotated by multiplication by `r`. -/
def triRot (r : ℂ) (hr : ‖r‖ = 1) : Torus :=
  unitTorus (r * triTorus.ω 0) (r * triTorus.ω 1)
    (by rw [crs_rotate _ hr, triTorus.area, triTorus_N, Nat.cast_one])

lemma triRot_N (r : ℂ) (hr : ‖r‖ = 1) : (triRot r hr).N = 1 := rfl

lemma triRot_lat (r : ℂ) (hr : ‖r‖ = 1) (k : Fin 2 → ℤ) :
    (triRot r hr).lat k = r * triTorus.lat k := by
  rw [triRot, Torus.lat, clat, unitTorus_zero, unitTorus_one, Torus.lat, clat]
  ring

lemma triRot_ak (r : ℂ) (hr : ‖r‖ = 1) (k : Fin 2 → ℤ) :
    (triRot r hr).ak k = r * triTorus.ak k := by
  rw [Torus.ak, Torus.ak, triRot_lat, triRot_N, triTorus_N, mul_div_assoc]

namespace Torus

variable {T S : Torus} {u : ℂ → ℂ} {c : ℂ}

/-- Magnetic translation preserves quasiperiodicity, allowing the phase to vary. -/
lemma quasiPeriodic_magTrans {u : ℂ → ℂ} (hq : QuasiPeriodic S.ω u) (a : ℂ) :
    QuasiPeriodic S.ω (magTrans a u) := by
  intro k
  obtain ⟨c,hc,h⟩ := hq k
  let b := clat S.ω k
  have he : magTrans b u = c • u := funext h
  refine ⟨mode b a * c, ?_, fun z => ?_⟩
  · rw [norm_mul, hc, mode, Complex.norm_exp]
    simp
  · change magTrans b (magTrans a u) z = _
    have hh := magTrans_magTrans a b u z
    rw [he, magTrans_smul, Pi.smul_apply, smul_eq_mul, add_comm a,
      crs_antisymm b a] at hh
    rw [magTrans_magTrans, mul_assoc (mode b a), hh, ← mul_assoc (mode b a), mode, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- For a one-flux zero lattice, the period laws follow from the divisor on
any cell where the wave is known to obey magnetic boundary conditions. -/
theorem SimpleZeros.one_flux_quasiPeriodic (h : S.SimpleZeros c u) (hS : S.N = 1)
    (hu : IsLLL u) (hq : QuasiPeriodic T.ω u) : QuasiPeriodic S.ω u := by
  have hsub := h.subperiod hq
  have hθ : S.SimpleZeros c (SQ.magTrans c S.thetaWave) := by
    simpa only [add_zero] using
      (thetaWave_simpleZeros hS).magTrans S.isLLL_thetaWave c
  have hqθ := quasiPeriodic_magTrans (S := S) (thetaWave_quasiPeriodic hS) c
  obtain ⟨d,hd⟩ := hθ.proportional hu (isLLL_magTrans c S.isLLL_thetaWave)
    hq (hsub.quasiPeriodic hqθ) (fun z hz => (h.1 z).mpr ((hθ.1 z).mp hz))
  intro k
  obtain ⟨a,ha,he⟩ := hqθ k
  refine ⟨a,ha,fun z => ?_⟩
  rw [hd, magTrans_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, he]
  ring

end Torus
end
end SQ
