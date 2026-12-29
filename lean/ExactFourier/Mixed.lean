import ExactFourier.Conditions
import ExactFourier.Interlaced

/-!
# Equality conditions for all interlaced states

For a nonzero mixed overlap the translated first wave must have the same
magnetic eigenvalues on the one-flux lattice as the second. Consequently
the displacement differs from the difference of the shifts by a period.
This treats distinct boundary phases and coincident phases uniformly.
-/

open SQ SQ.Torus TriangularVortexLattices TriangularVortexLattices.ExactCertificates
open scoped Real ComplexConjugate InnerProductSpace Classical

namespace Vortex
noncomputable section

set_option maxHeartbeats 550000

variable {T S : Torus} {K : ℕ} {U : Fin K → State T} {u v w : State T}

private lemma translate_eigen {a c : ℂ} {f : ℂ → ℂ} (h : magTrans a f = c • f) (b : ℂ) :
    magTrans a (magTrans b f) = (mode a b * c) • magTrans b f := by
  funext z
  have he := magTrans_magTrans b a f z
  rw [h,magTrans_smul,Pi.smul_apply,smul_eq_mul,add_comm b,crs_antisymm a b] at he
  rw [magTrans_magTrans,Pi.smul_apply,smul_eq_mul,mul_assoc (mode a b),he,
    ← mul_assoc (mode a b),mode,← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma translated_eigen {a c x : ℂ} (h : Translated u v x)
    (he : magTrans a u.u.fn = c • u.u.fn) :
    magTrans a v.u.fn = (mode a x * c) • v.u.fn := by
  obtain ⟨d,_,hd⟩ := h
  rw [hd,magTrans_smul,translate_eigen he,smul_comm]

private lemma common_eigenvalue {p : T.Phase} {v w : Sp p} {a c b : ℂ}
    (hv : magTrans a v.fn = c • v.fn) (hw : magTrans a w.fn = b • w.fn)
    (hc : ‖c‖ = 1) (hn : ⟪v,w⟫_ℂ ≠ 0) : b = c := by
  have he : ⟪c • v,b • w⟫_ℂ = ⟪v,w⟫_ℂ := by
    have h := inner_translate v w a
    rw [hv,hw] at h
    exact h
  rw [inner_smul_left,inner_smul_right,← mul_assoc] at he
  have hc' : conj c * b = 1 := mul_right_cancel₀ hn (he.trans (one_mul _).symm)
  have h₁ : c * conj c = 1 := by rw [Complex.mul_conj',hc]; simp
  exact calc
    _ = c * (conj c * b) := by rw [← mul_assoc,h₁,one_mul]
    _ = c := by rw [hc',mul_one]

theorem mixed_displacement (hu : Aligned u S) (hS : S.N = 1) {x y : ℂ}
    (hv : Translated u v x) (hw : Translated u w y) {k : Label} (hn : mixedAmp v w k ≠ 0) :
    ∃ l, phaseShift v w + T.ak k + x - y = S.lat l := by
  let b := phaseShift v w + T.ak k
  let t := W (phaseShift v w) (phaseShift_spec v w) k v.u
  have hh : ∀ l, mode (b + x - y) (S.lat l) = 1 := by
    intro l
    obtain ⟨c,hc,he⟩ := hu.2 l
    have he' : magTrans (S.lat l) u.u.fn = c • u.u.fn := funext he
    have hx : magTrans (S.lat l) t.fn = (mode (S.lat l) b * (mode (S.lat l) x * c)) • t.fn :=
      translate_eigen (translated_eigen hv he') b
    have hy := translated_eigen hw he'
    have hcy : ‖mode (S.lat l) y * c‖ = 1 := by
      rw [norm_mul,hc,mode,Complex.norm_exp]
      simp
    have heq := common_eigenvalue hy hx hcy hn
    rw [← mul_assoc] at heq
    have hcancel := mul_right_cancel₀ (norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero)) heq
    apply mode_swap_eq_one
    rw [mode_sub,mode_add,hcancel,div_self (show mode (S.lat l) y ≠ 0 from Complex.exp_ne_zero _)]
  simpa only [b,ak,hS,Nat.cast_one,div_one] using (S.forall_mode_lat_iff _).mp hh

theorem Interlaced.sameOrthogonal (h : Interlaced U) : SameOrthogonal U := by
  obtain ⟨r,hr,a,d,u,hu,hg,hd⟩ := h
  intro i j hij hχ
  by_contra hn
  rw [← mixedAmp_zero _ _ hχ] at hn
  obtain ⟨l,hl⟩ := mixed_displacement hu (triRot_N r hr) (hd i) (hd j) hn
  rw [show phaseShift (U i) (U j) = 0 by simp [phaseShift,hχ],ak_zero,zero_add,zero_add] at hl
  exact hij (hg.distinct i j ⟨l,hl⟩)

theorem Interlaced.directShells (h : Interlaced U) : DirectShells U := by
  obtain ⟨r,hr,a,ha,hn,_,hm⟩ := h.modes
  have hK : 0 < K := by
    by_contra! he
    have hsq := norm_eis_sq a
    rw [ha, Nat.eq_zero_of_le_zero he] at hsq
    simp [hn] at hsq
  intro k hk hne
  have hin : ∃ j, T.ak k = eis a * (triRot r hr).lat j := by
    by_contra hout
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne) ((hm k).trans (ite_eq_right hout))
  obtain ⟨j,hj⟩ := hin
  have he : beta * (sk T k / (K : ℝ)) = (triNorm (j 0) (j 1) : ℝ) := by
    rw [fine_scale ha hj,mul_div_cancel_left₀ _ (by positivity),triTorus_mode]
  exact ⟨_,mode_on_shell (div_pos (sk_pos T hk) (by positivity)) he,he⟩

theorem Interlaced.mixedShells (h : Interlaced U) : MixedShells U := by
  obtain ⟨r,hr,a,d,u,hu,hg,hd⟩ := h
  intro i j k hk hne
  let b := phaseShift (U i) (U j) + T.ak k
  obtain ⟨l,hl⟩ := mixed_displacement hu (triRot_N r hr) (hd i) (hd j) hne
  obtain ⟨m,hm⟩ := hg.inside i
  obtain ⟨n,hn⟩ := hg.inside j
  let q := eisMul (eisConj a) l - m + n
  have hq : conj (eis a) * b = (triRot r hr).lat q := by
    unfold q
    rw [lat_add,sub_eq_add_neg,lat_add,lat_neg,triRot_lat_mul,eis_conj,
      ← hm,← hn,← hl]
    unfold b
    ring
  have he : beta * ((K : ℝ) * ‖mixedFreq (U i) (U j) k‖ ^ 2) = (triNorm (q 0) (q 1) : ℝ) := by
    rw [mixedFreq,norm_mul,norm_neg,Complex.norm_I,one_mul]
    change beta * ((K : ℝ) * ‖b‖ ^ 2) = _
    have he' : (K : ℝ) = ‖conj (eis a)‖ ^ 2 := by
      rw [Complex.norm_conj,norm_eis_sq,hg.index]
      push_cast
      rfl
    rw [he', ← mul_pow, ← norm_mul, hq,triRot_lat,norm_mul,hr,one_mul,tri_mode]
  have hK := hg.pos
  exact ⟨_,mode_on_shell (mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr hk) 2)) he,he⟩

theorem Interlaced.conditions (h : Interlaced U) :
    SameOrthogonal U ∧ DirectShells U ∧ MixedShells U :=
  ⟨h.sameOrthogonal,h.directShells,h.mixedShells⟩

end
end Vortex
