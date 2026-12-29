import ExactEnergy.Orbit
import ExactEnergy.Coherent
import ExactIntegration.SquareNumerics
import ExactFourier.Attainment

/-!
# Sharpness of the repulsive contact interval

On the area-K triangular cell every orthonormal basis attains the total
density endpoint by the Heisenberg trace. The eigenbasis from Orbit has
large individual contact energies. Thus it beats the interlaced value
whenever the coefficient of the individual term is negative.
-/

open SQ SQ.Torus Set
open scoped Real InnerProductSpace
noncomputable section
namespace Vortex

variable {T : Torus} {K : ℕ} {p : T.Phase}

def basisTuple (e : OrthonormalBasis (Fin K) ℂ (Sp p)) (i : Fin K) : State T :=
  ⟨p,e i,e.orthonormal.norm_eq_one i⟩

lemma totalAmp_basisTuple (e : OrthonormalBasis (Fin K) ℂ (Sp p)) (k : Label) :
    totalAmp (basisTuple e) k = LinearMap.trace ℂ (Sp p) ((rep p).U k) := by
  rw [LinearMap.trace_eq_sum_inner _ e]
  rfl

/-- Exact endpoint energy of any complete orthonormal basis. -/
theorem multiEnergy_basisTuple (e : OrthonormalBasis (Fin K) ℂ (Sp p)) (a b : ℝ) :
    multiEnergy a b 1 (basisTuple e) =
      (T.N : ℝ)^2 * ∑' m : Label, w a b (‖T.lat m‖^2) := by
  let i (m : Label) := (T.N : ℤ) • m
  have hi : Function.Injective i := by
    intro m n he
    exact centralShift_injective T 0 (congrArg (fun k : Label => k - 0) he)
  have ht (k : Label) : multiPower 1 (basisTuple e) k =
      ‖LinearMap.trace ℂ (Sp p) ((rep p).U k)‖^2 := by
    simp [multiPower, totalAmp_basisTuple]
  have hs : Function.support (fun k : Label =>
      w a b (sk T k) * multiPower 1 (basisTuple e) k) ⊆ Set.range i := by
    intro k hk
    by_contra hn
    have hz := trace_eq_zero_of_noncentral p k (fun m he => hn ⟨m,he⟩)
    apply hk
    change w a b (sk T k) * multiPower 1 (basisTuple e) k = 0
    rw [ht, hz, norm_zero, zero_pow two_ne_zero, mul_zero]
  rw [multiEnergy, ← hi.tsum_eq hs, ← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [ht]
  unfold i
  rw [sk, T.ak_smul_N, trace_central, finrank_sp, norm_mul, p.norm, Complex.norm_natCast,
    one_mul, mul_comm]

private lemma area_tri_scaled (K : ℕ) :
    crs (↑(√K) * triBasis 0) (↑(√K) * triBasis 1) = (K : ℝ) := by
  have ht : crs (triBasis 0) (triBasis 1) = 1 := by
    rw [triBasis_zero, triBasis_one, triArea]
  have he : crs (↑(√K) * triBasis 0) (↑(√K) * triBasis 1) =
      (√K)^2 * crs (triBasis 0) (triBasis 1) := by
    generalize √(K : ℝ) = x
    simp [crs, Complex.mul_im, Complex.mul_re]
    ring
  rw [he, ht, mul_one, Real.sq_sqrt (by positivity)]

/-- The unrotated triangular torus of flux K. -/
def triFlux (hK : 0 < K) : Torus where
  ω := basisOfLinearIndependentOfCardEqFinrank
    (independent_of_area ((area_tri_scaled K).trans_ne (by positivity)))
    (Module.finrank_eq_card_basis Complex.basisOneI).symm
  N := K
  N_pos := hK
  area := by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact area_tri_scaled K

lemma triFlux_norm_lat (hK : 0 < K) (k : Label) :
    ‖(triFlux hK).lat k‖^2 = K * sk triTorus k := by
  have he : (triFlux hK).lat k = ↑(√K) * triTorus.lat k := by
    simp [lat, clat, triFlux, triBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    ring
  rw [he, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), sk, ak, triTorus_N, Nat.cast_one, div_one]

lemma triFlux_sk (hK : 0 < K) (k : Label) :
    sk (triFlux hK) k = sk triTorus k / K := by
  rw [sk, ak, norm_div, div_pow, triFlux_norm_lat, Complex.norm_natCast,
    show (triFlux hK).N = K from rfl]
  field_simp

theorem triFlux_endpoint {hK : 0 < K} {p : (triFlux hK).Phase}
    (e : OrthonormalBasis (Fin K) ℂ (Sp p)) (a b : ℝ) :
    multiEnergy a b 1 (basisTuple e) =
      (K : ℝ)^2 * theta triTorus (fun x => w a b (K * x)) := by
  rw [multiEnergy_basisTuple]
  simp only [triFlux_norm_lat, theta]
  rfl

open SquareBounds in
private theorem first_row_gt (hK : 3 ≤ K) :
    1 / 6 < G 1 ((1 / triBeta) / K) := by
  let x := G 1 ((1 / triBeta) / K)
  have hk : 3 ≤ (K : ℝ) := by exact_mod_cast hK
  have hk₀ : (0 : ℝ) < K := by linarith
  have he : base .triangle ≤ x^3 := by
    rw [base, step, show x = G _ _ from rfl, G, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    change -(π * (1 / triBeta)) ≤ _
    have hd : 0 < triBeta := triBeta_pos
    norm_num
    field_simp
    nlinarith [Real.pi_pos]
  have h := triangle_base.1.trans he
  by_contra! hh
  have h' : x^3 ≤ (1 / 6 : ℝ)^3 := pow_le_pow_left₀ (G_pos _ _).le hh 3
  linarith

private theorem contact_row_high {hK : 0 < K} (hk : 3 ≤ K) (u : State (triFlux hK))
    (hq : ∀ j : ℤ, q u ![j,0] = 1) : theta triTorus (G 1) < spectrum u (G 1) := by
  let s : Finset Label := {0, ![1,0], ![-1,0]}
  have ht := (summable_Gq u one_pos).sum_le_tsum s
    (fun k _ => mul_nonneg (G_pos _ _).le (q_bounds u k).1)
  have h₀ : (0 : Label) ≠ ![1,0] := fun he => by simpa using congrFun he 0
  have h₁ : (0 : Label) ≠ ![-1,0] := fun he => by simpa using congrFun he 0
  have h₂ : (![1,0] : Label) ≠ ![-1,0] := fun he => by simpa using congrFun he 0
  have hr (j : ℤ) (hj : j ^ 2 = 1) : sk (triFlux hK) ![j,0] = (1 / triBeta) / K := by
    rw [triFlux_sk, sk, ak, triTorus_N, Nat.cast_one, div_one, norm_tri_lat_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, mul_zero, zero_pow
      two_ne_zero, add_zero, ← Int.cast_pow, hj, Int.cast_one]
  have hm := first_row_gt hk
  refine SquareBounds.theta_tri_lt.trans (lt_of_lt_of_le ?_ ht)
  simp only [s, Finset.sum_insert (show (0:Label) ∉ ({![1,0],![-1,0]} : Finset Label) by
    simp [h₀,h₁]), Finset.sum_insert (show (![1,0]:Label) ∉ ({![-1,0]} : Finset Label) by simp [h₂]),
    Finset.sum_singleton, hq, q_zero, sk_zero, G_zero, hr 1 (by norm_num), hr (-1) (by norm_num)]
  linarith

/-- A single basis works at the total endpoint for every multiplier,
and each member has excess contact energy. -/
theorem exists_high_basis (hK : 3 ≤ K) :
    ∃ (S : Torus) (U : Fin K → State S), S.N = K ∧
      (∀ a b, multiEnergy a b 1 U =
        (K : ℝ)^2 * theta triTorus (fun x => w a b (K * x))) ∧
      (∀ i, theta triTorus (G 1) < spectrum (U i) (G 1)) := by
  have hk : 0 < K := by omega
  obtain ⟨u⟩ := state_nonempty (triFlux hk)
  obtain ⟨e, he⟩ := exists_orbit_basis u.phase
  refine ⟨triFlux hk, basisTuple e, rfl, triFlux_endpoint e, fun i => ?_⟩
  apply contact_row_high hK
  intro j
  change ‖⟪e i, (rep u.phase).U ![j,0] (e i)⟫_ℂ‖^2 = 1
  rw [(he i i _).1 (by simp), one_pow]

/-- The total-density endpoint is also attained by arrays with no
triangular component. -/
theorem exists_nontriangular_endpoint (hK : 3 ≤ K) :
    ∃ (S : Torus) (U : Fin K → State S), S.N = K ∧
      (∀ a b, multiEnergy a b 1 U =
        (K : ℝ)^2 * theta triTorus (fun x => w a b (K * x))) ∧
      (∀ i, ¬ Triangular (U i)) := by
  obtain ⟨S,U,hS,ht,hu⟩ := exists_high_basis hK
  exact ⟨S,U,hS,ht,fun i h => (hu i).ne' (triangular_spectrum _ h _)⟩

theorem repulsive_contact_counterexample (hK : 3 ≤ K) {a α : ℝ} (ha : 0 ≤ a) (hα : 1 < α) :
    ∃ (S : Torus) (U : Fin K → State S),
      multiEnergy a 0 α U <
        (1 - α) * K * theta triTorus (w a 0) +
        α * (K : ℝ)^2 * theta triTorus (fun x => w a 0 (K * x)) := by
  obtain ⟨S,U,_,ht,hu⟩ := exists_high_basis hK
  have hk : 0 < K := by omega
  have hw : w a 0 = G 1 := by ext x; simp [w]
  have he : (K : ℝ) * theta triTorus (w a 0) < ∑ i, energy a 0 (U i) := by
    let : NeZero K := ⟨hk.ne'⟩
    have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin K))
      (fun i _ => hu i)
    simpa [energy_eq,hw] using hs
  refine ⟨S,U,?_⟩
  rw [multiEnergy_affine U ha, ht, mul_assoc (1 - α), mul_assoc α]
  exact add_lt_add_left (mul_lt_mul_of_neg_left he (sub_neg.mpr hα)) _

end Vortex
end
