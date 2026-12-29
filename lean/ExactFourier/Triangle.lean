import ExactFourier.Rotation
import SQ.A.Pairing

/-!
# Vortices in one-flux cells, arbitrary phases and larger cells

The unnormalized theta product is a nonzero section. Translating it realizes
every boundary phase. A single one-flux wave also supplies a section over
each compatible larger cell. The Heisenberg dimension formula then applies
at every positive integer flux.
-/

open Complex

set_option maxHeartbeats 1000000
open scoped Real ComplexConjugate InnerProductSpace

namespace SQ.Torus

noncomputable section

variable {T S : Torus}

lemma Sp.quasi_periodic {p : T.Phase} (u : Sp p) : QuasiPeriodic T.ω u.fn := by
  intro k
  exact ⟨p.χ k, p.norm k, congrFun ((u : T.V p.χ).2.2 k)⟩

lemma Sp.isLLL {p : T.Phase} (u : Sp p) : IsLLL u.fn := (u : T.V p.χ).2.1

lemma Subperiod.mass_eq (h : T.Subperiod S) {p : S.Phase} (u : Sp p) :
    mass T.ω u.fn = mass S.ω u.fn := by
  apply h.cellAvg_eq ((continuous_fn u).norm.pow 2)
  intro j z
  simp only [Pi.pow_apply, norm_fn_periodic]

/-- Translation to a different phase does not change the norm. -/
lemma exists_phase_translate {p : T.Phase} (u : Sp p) (p' : T.Phase) :
    ∃ (v : Sp p') (a : ℂ), v.fn = magTrans a u.fn ∧ ‖v‖ = ‖u‖ := by
  obtain ⟨κ,hκ⟩ := exists_kappa p p'
  refine ⟨W κ hκ 0 u, κ + T.ak 0, rfl, ?_⟩
  have h := inner_W κ hκ 0 u u
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hs : ‖W κ hκ 0 u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

lemma Sp.of_fn {u : ℂ → ℂ} (hu : IsLLL u) (hq : QuasiPeriodic T.ω u) :
    ∃ (p : T.Phase) (x : Sp p), x.fn = u := by
  obtain ⟨p,hp⟩ := exists_phase hu hq
  exact ⟨p, Sp.mk u hp, rfl⟩

lemma Sp.norm_one_of_mass {p : T.Phase} (u : Sp p) (h : mass T.ω u.fn = 1) :
    ‖u‖ = 1 := by
  have he := (norm_sq_eq_mass u).trans h
  nlinarith [norm_nonneg u]

lemma Subperiod.restrict_unit (h : T.Subperiod S) {p : T.Phase} (u : Sp p)
    (hu : ‖u‖ = 1) (hq : QuasiPeriodic S.ω u.fn) :
    ∃ (q : S.Phase) (v : Sp q), ‖v‖ = 1 ∧ u.fn = v.fn := by
  obtain ⟨q,v,hv⟩ := Sp.of_fn u.isLLL hq
  refine ⟨q, v, v.norm_one_of_mass ?_, hv.symm⟩
  rw [← h.mass_eq v, hv]
  change ms u = 1
  rw [← norm_sq_eq_mass, hu, one_pow]

lemma Sp.normalize_unit {p : T.Phase} (u : Sp p) (hu : u.fn ≠ 0) :
    ∃ (v : Sp p) (d : ℂ), ‖v‖ = 1 ∧ d ≠ 0 ∧ v.fn = d • u.fn := by
  have hu' : u ≠ 0 := fun he => hu (congrArg Sp.fn he)
  have hn := norm_ne_zero_iff.mpr hu'
  refine ⟨(‖u‖ : ℂ)⁻¹ • u, (‖u‖ : ℂ)⁻¹, ?_, inv_ne_zero (Complex.ofReal_ne_zero.mpr hn), rfl⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]

/-- Any compatible cell, with any boundary phases, carries a normalized one-flux
wave whose simple zeros lie on the smaller cell's period lattice. -/
theorem Subperiod.exists_one_flux (h : T.Subperiod S) (hS : S.N = 1) (p : T.Phase) :
    ∃ (u : Sp p) (q : S.Phase) (v : Sp q) (c : ℂ),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u.fn = v.fn ∧ S.SimpleZeros c u.fn := by
  obtain ⟨p₀,u₀,h₀⟩ := Sp.of_fn S.isLLL_thetaWave (h.quasiPeriodic (thetaWave_quasiPeriodic hS))
  have hzero := thetaWave_simpleZeros hS
  obtain ⟨w,d,hw,hd,hdw⟩ := u₀.normalize_unit (by rw [h₀]; exact hzero.ne_zero)
  obtain ⟨u,a,he,hu⟩ := exists_phase_translate w p
  have hu' : ‖u‖ = 1 := hu.trans hw
  have hfn : u.fn = magTrans a (d • S.thetaWave) := by rw [he, hdw, h₀]
  have hsimple : S.SimpleZeros (a + 0) u.fn := by
    rw [hfn]
    exact (hzero.smul S.isLLL_thetaWave hd).magTrans (isLLL_smul d S.isLLL_thetaWave) a
  have hq : QuasiPeriodic S.ω u.fn := by
    rw [hfn]
    apply quasiPeriodic_magTrans (S := S)
    intro k
    obtain ⟨c,hc,hc'⟩ := thetaWave_quasiPeriodic hS k
    refine ⟨c, hc, fun z => ?_⟩
    rw [magTrans_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hc']
    ring
  obtain ⟨q,v,hv,hev⟩ := h.restrict_unit u hu' hq
  exact ⟨u, q, v, a + 0, hu', hv, hev, hsimple⟩

/-- Every integer-flux cell is compatible with some one-flux cell. -/
theorem exists_one_flux_subperiod (T : Torus) : ∃ S : Torus, T.Subperiod S ∧ S.N = 1 := by
  have ha : crs (T.ω 0 / T.N) (T.ω 1) = 1 := by
    have hh := crs_div_nat (T.ω 0) (T.ω 1) T.N 1
    simpa [T.area, T.N_neR] using hh
  refine ⟨unitTorus _ _ ha, fun k => ⟨![T.N * k 0, k 1], ?_⟩, rfl⟩
  rw [lat, lat, clat, clat, unitTorus_zero, unitTorus_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  have hn := T.N_ne
  field_simp

/-- One flux, arbitrary boundary phases. -/
theorem exists_unit_sp (hT : T.N = 1) (p : T.Phase) : ∃ u : Sp p, ‖u‖ = 1 := by
  obtain ⟨u, _, _, _, hu, _⟩ := (Subperiod.refl T).exists_one_flux hT p
  exact ⟨u, hu⟩

/-- A normalized section exists at every positive integer flux. -/
theorem exists_unit_sp_of_phase (p : T.Phase) : ∃ u : Sp p, ‖u‖ = 1 := by
  obtain ⟨S,h,hS⟩ := T.exists_one_flux_subperiod
  obtain ⟨u, _, _, _, hu, _⟩ := h.exists_one_flux hS p
  exact ⟨u, hu⟩

/-- The dimension of each space of sections is the flux. -/
theorem finrank_sp (p : T.Phase) : Module.finrank ℂ (Sp p) = T.N := by
  obtain ⟨u,hu⟩ := exists_unit_sp_of_phase p
  have hne : Nontrivial (Sp p) := ⟨u, 0, by intro h; simp [h] at hu⟩
  exact (rep p).dim_eq (stdOrthonormalBasis ℂ (Sp p)) T.N_pos
    (Module.finrank_pos_iff.mpr hne) Sp.finrank_le

theorem one_flux_smul (hT : T.N = 1) {p : T.Phase} (u v : Sp p) (hu : u ≠ 0) :
    ∃ d : ℂ, d • u = v :=
  (finrank_eq_one_iff_of_ne_zero' u hu).mp ((finrank_sp p).trans hT) v

/-- For fixed phases the only freedom in a normalized one-flux wave is its global phase. -/
theorem one_flux_unique (hT : T.N = 1) {p : T.Phase} (u v : Sp p)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ d • u = v := by
  obtain ⟨d,hd⟩ := one_flux_smul hT u v (by intro e; simp [e] at hu)
  rw [← hd, norm_smul, hu, mul_one] at hv
  exact ⟨d, hv, hd⟩

/-- With different phases the freedom is magnetic translation and a global phase. -/
theorem one_flux_translate (hT : T.N = 1) {p q : T.Phase} (u : Sp p) (v : Sp q)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ a d : ℂ, ‖d‖ = 1 ∧ v.fn = d • magTrans a u.fn := by
  obtain ⟨w,a,hw,hn⟩ := exists_phase_translate u q
  obtain ⟨d,hd,he⟩ := one_flux_unique hT w v (hn.trans hu) hv
  rw [← he]
  exact ⟨a, d, hd, by rw [← hw]; rfl⟩

/-- Every nonzero one-flux wave has one simple vortex per cell. -/
theorem one_flux_simpleZeros (hT : T.N = 1) {p : T.Phase} (u : Sp p) (hu : u ≠ 0) :
    ∃ c, T.SimpleZeros c u.fn := by
  obtain ⟨v,_,_,c,hv,_,_,hz⟩ := (Subperiod.refl T).exists_one_flux hT p
  obtain ⟨d,hd⟩ := one_flux_smul hT v u (by intro he; simp [he] at hv)
  have hd' : d ≠ 0 := by intro he; rw [he, zero_smul] at hd; exact hu hd.symm
  rw [← hd]
  exact ⟨c, hz.smul v.isLLL hd'⟩

/-- The canonical triangular cell, with prescribed boundary phase. -/
theorem exists_triangular_wave (p : triTorus.Phase) :
    ∃ (u : Sp p) (c : ℂ), ‖u‖ = 1 ∧ triTorus.SimpleZeros c u.fn := by
  obtain ⟨u, _, _, c, hu, _, _, hz⟩ :=
    (Subperiod.refl triTorus).exists_one_flux triTorus_N p
  exact ⟨u, c, hu, hz⟩

end
end SQ.Torus
