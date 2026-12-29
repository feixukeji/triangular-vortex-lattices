import ExactFourier.HirotaNormal
import ExactIntegration.HirotaZeroFree
import Vortex.GapRigidity

/-!
# Classification of entire solutions of the fourth Hirota equation

The repeated simple zeros of a triangular reference wave exclude the
degenerate linear solution. Every other normalized nondegenerate solution
matches this reference after a complex rescaling.
-/

open SQ SQ.Torus
namespace Vortex.Hirota
noncomputable section

set_option maxHeartbeats 550000

variable {F G : ℂ → ℂ}

private lemma undo {A b c D e : ℂ} (hA : A ≠ 0) (hD : D ≠ 0)
    (he : ∀ x, A * (Complex.exp (b*x) * F (c+x)) = D * Complex.exp (e*x) * G x) :
    ∃ K d : ℂ, K ≠ 0 ∧ ∀ x, F x = K * Complex.exp (d*x) * G (x-c) := by
  refine ⟨D / A * Complex.exp (-(e-b)*c),e-b,
    mul_ne_zero (div_ne_zero hD hA) (Complex.exp_ne_zero _),fun x => ?_⟩
  have hx := he (x-c)
  rw [add_sub_cancel] at hx
  apply mul_left_cancel₀ (mul_ne_zero hA (Complex.exp_ne_zero (b*(x-c))))
  rw [mul_assoc A,hx]
  have hex : Complex.exp (e*(x-c)) = Complex.exp (b*(x-c)) *
      Complex.exp (-(e-b)*c) * Complex.exp ((e-b)*x) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    ring
  rw [hex]
  field_simp

private lemma reference (v : State triTorus) :
    ∃ D e k : ℂ, D ≠ 0 ∧ Normalized (fun x => D * (Complex.exp (e*x) * hf v.u.fn (k+x))) ∧
      iteratedDeriv 7 (fun x => D * (Complex.exp (e*x) * hf v.u.fn (k+x))) 0 ≠ 0 := by
  have hv : v.u ≠ 0 := by
    intro he
    have h := v.unit
    simp [he] at h
  obtain ⟨k,hk⟩ := one_flux_simpleZeros triTorus_N v.u hv
  have hz : hf v.u.fn k = 0 := by
    have h := (hk.1 k).mpr ⟨0,by rw [lat_zero,add_zero]⟩
    simp [SQ.hf,h]
  have hn : iteratedDeriv 1 (hf v.u.fn) k ≠ 0 := by
    simpa only [lat_zero,add_zero,iteratedDeriv_one] using hk.2 0
  obtain ⟨D,e,hD,hg⟩ :=
    (triangular v (triangular_on_triTorus v)).normalize v.u.isLLL k hz hn
  refine ⟨D,e,k,hD,hg,fun he => ?_⟩
  let j : Label := ![1,0]
  have hj : triTorus.lat j ≠ 0 := by
    have hp : 0 < ‖triTorus.lat j‖^2 := by
      rw [norm_tri_lat_sq]
      norm_num [j,triBeta_pos]
    intro h
    simp [h] at hp
  have h₀ := (hk.vortex j).1
  have hh := congrFun (hg.eq_id he) (triTorus.lat j)
  simp [SQ.hf,h₀,hj.symm] at hh

/-- Entire solutions are affine exponentials or exponential multiples of
a translated and rescaled triangular theta function. -/
theorem classify (h : Hirota F) (hd : Differentiable ℂ F) (v : State triTorus) :
    (∃ A b p q : ℂ, ∀ x, F x = A * Complex.exp (b*x) * (p*x+q)) ∨
    (∃ A b r c : ℂ, A ≠ 0 ∧ r ≠ 0 ∧
      ∀ x, F x = A * Complex.exp (b*x) * hf v.u.fn (r*x+c)) := by
  by_cases hF : F = 0
  · exact Or.inl ⟨0,0,0,0,by simp [hF]⟩
  by_cases hz : ∃ c, F c = 0
  · obtain ⟨c,hc⟩ := hz
    obtain ⟨A,b,hA,hw⟩ := h.normalize hd c hc (h.simple hd hF hc)
    by_cases h₇ : iteratedDeriv 7 (fun x => A * (Complex.exp (b*x) * F (c+x))) 0 = 0
    · have he (x : ℂ) : A * (Complex.exp (b*x) * F (c+x)) =
          1 * Complex.exp (0*x) * id x := by
        simpa using congrFun (hw.eq_id h₇) x
      obtain ⟨K,d,_,he'⟩ := undo hA one_ne_zero he
      exact Or.inl ⟨K,d,1,-c,fun x => by simpa [sub_eq_add_neg] using he' x⟩
    obtain ⟨D,e,k,hD,hg,hg₇⟩ := reference v
    obtain ⟨r,hr,hr'⟩ := hw.compare hg h₇ hg₇
    have he (x : ℂ) : A * (Complex.exp (b*x) * F (c+x)) =
        (r⁻¹ * D) * Complex.exp ((e*r)*x) * hf v.u.fn (k+r*x) := by
      rw [hr' x, mul_assoc e]
      ring
    obtain ⟨K,d,hK,he'⟩ := undo (G := fun x => hf v.u.fn (k+r*x))
      hA (mul_ne_zero (inv_ne_zero hr) hD) he
    exact Or.inr ⟨K,d,r,k-r*c,hK,hr,fun x => by
      rw [he', show k+r*(x-c) = r*x+(k-r*c) by ring]⟩
  · obtain ⟨A,b,he⟩ := h.zeroFree hd (not_exists.mp hz)
    exact Or.inl ⟨A,b,0,1,fun x => by simpa using he x⟩

end
end Vortex.Hirota
