import ExactFourier.HirotaDecay
import ExactFourier.Attainment

/-!
# Polynomial bounds along lattice rays

An exponential of a quadratic bounded by a polynomial on all positive
integers has nonpositive leading coefficient. When that coefficient
vanishes the same assertion holds for the linear term.
-/

open SQ SQ.Torus Filter TriangularVortexLattices.ExactEnergy
open scoped Real Topology ComplexConjugate
noncomputable section
namespace Vortex

namespace Rays

private theorem scalar_bound {A B C K M : ℝ} (hK : 0 < K)
    (he : ∀ n : ℕ, 1 ≤ (n:ℝ) → K * Real.exp (A*n^2 + B*n + C) ≤ M * n^4) :
    A < 0 ∨ A = 0 ∧ B ≤ 0 := by
  by_contra! hn
  obtain ⟨δ,hδ,h⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, δ ≤ A*n + B := by
    rcases hn.1.eq_or_lt with h|h
    · refine ⟨B,hn.2 h.symm,Eventually.of_forall fun n => ?_⟩
      simp [← h]
    · refine ⟨1,one_pos,?_⟩
      exact (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop h)).eventually
        (eventually_ge_atTop 1)
  let L := K * Real.exp C * δ^5 / 120
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨n,hn,h₁,h₂⟩ := (h.and ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (M/L))))).exists
  have h₀ : 0 < (n:ℝ) := zero_lt_one.trans_le h₁
  have h₃ := Real.pow_div_factorial_le_exp (δ*n) (by positivity) 5
  have h₄ : Real.exp (δ*n) ≤ Real.exp (A*n^2 + B*n) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hn h₀.le])
  have h₅ : L*n^5 ≤ M*n^4 := by
    refine le_trans ?_ (he n h₁)
    rw [Real.exp_add _ C, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h₃.trans h₄) hK.le) (Real.exp_pos C).le)
    unfold L
    norm_num [Nat.factorial]
    ring_nf
    exact le_rfl
  have h₆ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hL).mp h₂) (pow_pos h₀ 4)
  linarith only [h₅,h₆]

private theorem quadratic_expand (a : ℝ) (d x w : ℂ) (n : ℕ) :
    a * ‖x + n*w‖^2 + 2 * (d*(x + n*w)).re =
      (a * ‖w‖^2) * n^2 + (2*a*(w * conj x).re + 2*(d*w).re)*n +
        (a * ‖x‖^2 + 2*(d*x).re) := by
  rw [add_comm x, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add,
    Complex.normSq_mul, Complex.normSq_natCast, mul_assoc, mul_add d, mul_left_comm d,
    Complex.add_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im]
  ring

theorem ray_bound {v : State triTorus} {f : C(ℂ,ℂ)} {m : ℕ} (hm : f ∈ fieldBall m)
    {K a : ℝ} {d r c x : ℂ} (hK : 0 < K) (hr : r ≠ 0)
    (hx : 0 < density v (r*x+c))
    (he : ∀ z, planeDensity z f =
      K * Real.exp (a * ‖z‖^2 + 2 * (d*z).re) * density v (r*z+c))
    (j : Label) :
    let w := triTorus.lat j / r
    a * ‖w‖^2 < 0 ∨ a * ‖w‖^2 = 0 ∧ 2*a*(w*conj x).re + 2*(d*w).re ≤ 0 := by
  let w := triTorus.lat j / r
  apply scalar_bound (K := K * density v (r*x+c)) (C := a * ‖x‖^2 + 2*(d*x).re)
    (M := m*(1+‖x‖+‖w‖)^4) (mul_pos hK hx)
  intro n hn
  have hp : density v (r*(x + n*w)+c) = density v (r*x+c) := by
    have h := Complex.ofReal_injective (density_periodic v ((n:ℤ) • j) (r*(x + n*w)+c))
    rw [lat_zsmul, Int.cast_natCast, show r*(x + n*w)+c - (n:ℂ)*triTorus.lat j = r*x+c by
      unfold w
      field_simp
      ring] at h
    exact h.symm
  have hb : 1 + ‖x + n*w‖ ≤ (1+‖x‖+‖w‖) * n := by
    have h := norm_add_le x ((n:ℂ)*w)
    rw [norm_mul, Complex.norm_natCast] at h
    linarith only [h, mul_le_mul_of_nonneg_right hn (show 0 ≤ 1+‖x‖ by positivity)]
  rw [← quadratic_expand]
  have h₀ := hm.2 (x + n*w)
  change planeDensity _ f ≤ _ at h₀
  rw [he, hp, mul_right_comm K] at h₀
  refine h₀.trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 4) (by positivity)

private theorem point (v : State triTorus) {r : ℂ} (hr : r ≠ 0) (c : ℂ) :
    ∃ x, 0 < density v (r*x+c) := by
  have hp : ∃ z, v.u.fn z ≠ 0 := by
    by_contra! hn
    have he : v.u = 0 := Subtype.ext (funext hn)
    have h := v.unit
    simp [he] at h
  obtain ⟨z,hz⟩ := hp
  refine ⟨(z-c)/r,?_⟩
  rw [mul_div_cancel₀ _ hr,sub_add_cancel,density]
  exact sq_pos_of_pos (norm_pos_iff.mpr hz)

private theorem real_parts_vanish {r d : ℂ} (hr : r ≠ 0)
    (hd : ∀ j : Label, (d * (triTorus.lat j / r)).re = 0) : d = 0 := by
  let u := d * ((triLength:ℂ) / r)
  have h₀ := hd ![1,0]
  have h₁ := hd ![0,1]
  have hω₀ : triTorus.ω 0 = triLength := triBasis_zero
  have hω₁ : triTorus.ω 1 = triLength * triTau := triBasis_one
  simp [lat,clat,hω₀,hω₁] at h₀ h₁
  have hure : u.re = 0 := h₀
  have huτ : (u * triTau).re = 0 := by
    rw [show u * triTau = d * (↑triLength * triTau / r) by unfold u; ring]
    exact h₁
  have hui : u.im = 0 := by
    simp [Complex.mul_re, hure, triTau] at huτ
    exact huτ.resolve_right triBeta_pos.ne'
  have hu : u = 0 := Complex.ext hure hui
  have hpos : 0 < triLength := inv_pos.mpr (Real.sqrt_pos.mpr triBeta_pos)
  exact (mul_eq_zero.mp hu).resolve_right (div_ne_zero (by exact_mod_cast hpos.ne') hr)

theorem rigidity {v : State triTorus} {f : C(ℂ,ℂ)} {m : ℕ} (hm : f ∈ fieldBall m)
    {K a : ℝ} {d r c : ℂ} (hK : 0 < K) (hr : r ≠ 0)
    (he : ∀ z, planeDensity z f =
      K * Real.exp (a * ‖z‖^2 + 2 * (d*z).re) * density v (r*z+c)) :
    a < 0 ∨ a = 0 ∧ d = 0 := by
  obtain ⟨x,hx⟩ := point v hr c
  have h := ray_bound hm hK hr hx he
  by_cases ha : a < 0
  · exact Or.inl ha
  have h₀ : 0 ≤ a := le_of_not_gt ha
  have ha' : ∀ j, a * ‖triTorus.lat j / r‖^2 = 0 ∧
      2*a*(triTorus.lat j / r * conj x).re + 2*(d * (triTorus.lat j / r)).re ≤ 0 :=
    fun j => (h j).resolve_left (not_lt.mpr (by positivity))
  have hne : triTorus.lat ![1,0] ≠ 0 := by
    have hω₀ : triTorus.ω 0 = triLength := triBasis_zero
    have hpos : 0 < triLength := inv_pos.mpr (Real.sqrt_pos.mpr triBeta_pos)
    simp [lat,clat,hω₀,hpos.ne']
  have hz := (mul_eq_zero.mp (ha' ![1,0]).1).resolve_right
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (div_ne_zero hne hr)))
  refine Or.inr ⟨hz, real_parts_vanish hr ?_⟩
  intro j
  have h₁ := (ha' j).2
  have h₂ := (ha' (-j)).2
  rw [lat_neg, neg_div, mul_neg d, Complex.neg_re] at h₂
  rw [hz] at h₁ h₂
  linarith
end Rays

end Vortex
