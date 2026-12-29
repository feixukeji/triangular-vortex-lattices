module

public import ExactCertificates.NodeJets
public import ExactCertificates.Stability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Between a zero of the periodic product and its adjacent midpoint

We keep the vanishing sine factor out of the logarithm. Concavity gives
a chord bound for that sine. Log concavity of the remaining positive
product reduces its lower bound to the two endpoints.
-/

@[expose] public section
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real Set
namespace Far

def factor (x : ℝ) := (2 * sin (π/36*x))^2

def rest (r : ℤ) (x : ℝ) := ∏ j ∈ residues.erase r, factor (x-j)

theorem factor_nonneg (x : ℝ) : 0 ≤ factor x := sq_nonneg _

theorem rest_nonneg (r : ℤ) (x : ℝ) : 0 ≤ rest r x :=
  Finset.prod_nonneg (fun _ _ => factor_nonneg _)

theorem factor_neg (x : ℝ) : factor (-x) = factor x := by
  simp [factor, mul_neg]

theorem factor_abs (x : ℝ) : factor |x| = factor x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, factor_neg]

theorem factor_period (x : ℝ) : factor (x+36) = factor x := by
  rw [factor, factor, show π/36*(x+36) = π/36*x+π by ring,sin_add_pi]
  ring

theorem split (x : ℝ) {r : ℤ} (hr : r ∈ residues) :
    periodicProduct x = factor (x-r) * rest r x :=
  (Finset.mul_prod_erase residues (fun j => factor (x-j)) hr).symm

theorem nodeQ_eq (r : ℤ) : nodeQ r = 4*(π/36)^2 * rest r r := rfl

theorem rest_period (r : ℤ) (x : ℝ) : rest r (x+36) = rest r x := by
  apply Finset.prod_congr rfl
  intro j _
  rw [add_sub_right_comm, factor_period]

private theorem log_factor_pos {x y u v : ℝ} (hx : x ∈ Ioo (0:ℝ) 36)
    (hy : y ∈ Ioo (0:ℝ) 36) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1) :
    0 < factor x ∧ 0 < factor y ∧ 0 < factor (u*x+v*y) ∧
      u*log (factor x) + v*log (factor y) ≤ log (factor (u*x+v*y)) := by
  have h (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 36) : π/36*z ∈ Ioo (0:ℝ) π :=
    ⟨mul_pos (by positivity) hz.1,
      (mul_lt_mul_of_pos_left hz.2 (by positivity : 0 < π/36)).trans_eq (by ring)⟩
  have ha := h x hx
  have hb := h y hy
  have hp : 0 < 2 * sin (π/36*x) := mul_pos (by norm_num) (sin_pos_of_mem_Ioo ha)
  have hq : 0 < 2 * sin (π/36*y) := mul_pos (by norm_num) (sin_pos_of_mem_Ioo hb)
  have hc := strictConcaveOn_sin_Icc.concaveOn.2 (Ioo_subset_Icc_self ha)
    (Ioo_subset_Icc_self hb) hu hv he
  have hd := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hp) (mem_Ioi.mpr hq) hu hv he
  simp only [smul_eq_mul] at hc hd
  have hm : 0 < u * (2 * sin (π/36*x)) + v * (2 * sin (π/36*y)) :=
    (convex_Ioi (0:ℝ)) (mem_Ioi.mpr hp) (mem_Ioi.mpr hq) hu hv he
  have hl : u * (2 * sin (π/36*x)) + v * (2 * sin (π/36*y)) ≤
      2 * sin (π/36*(u*x+v*y)) := by
    rw [show π/36*(u*x+v*y) = u*(π/36*x)+v*(π/36*y) by ring]
    linarith only [hc]
  refine ⟨pow_pos hp _,pow_pos hq _,pow_pos (hm.trans_le hl) _,?_⟩
  simp only [factor, log_pow, Nat.cast_ofNat]
  linarith only [hd.trans (log_le_log hm hl)]

def SameSide (x y : ℝ) :=
  (x ∈ Ioo (0:ℝ) 36 ∧ y ∈ Ioo (0:ℝ) 36) ∨ (x ∈ Ioo (-36:ℝ) 0 ∧ y ∈ Ioo (-36:ℝ) 0)

private theorem log_factor {x y u v : ℝ} (hxy : SameSide x y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1) :
    0 < factor x ∧ 0 < factor y ∧ 0 < factor (u*x+v*y) ∧
      u*log (factor x) + v*log (factor y) ≤ log (factor (u*x+v*y)) := by
  rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact log_factor_pos hx hy hu hv he
  have h := log_factor_pos (x := -x) (y := -y)
    ⟨neg_pos.mpr hx.2,by linarith [hx.1]⟩ ⟨neg_pos.mpr hy.2,by linarith [hy.1]⟩ hu hv he
  rwa [mul_neg,mul_neg,← neg_add,factor_neg,factor_neg,factor_neg] at h

theorem rest_lower {r : ℤ} {x y u v : ℝ}
    (h : ∀ j ∈ residues.erase r, SameSide (x-j) (y-j))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u+v=1) :
    min (rest r x) (rest r y) ≤ rest r (u*x+v*y) := by
  have hm (j : ℤ) (hj : j ∈ residues.erase r) :
      0 < factor (x-j) ∧ 0 < factor (y-j) ∧ 0 < factor (u*x+v*y-j) ∧
      u*log (factor (x-j)) + v*log (factor (y-j)) ≤ log (factor (u*x+v*y-j)) := by
    rw [show u*x+v*y-j = u*(x-j)+v*(y-j) by linear_combination (j:ℝ)*he]
    exact log_factor (h j hj) hu hv he
  have hx : 0 < rest r x := Finset.prod_pos fun j hj => (hm j hj).1
  have hy : 0 < rest r y := Finset.prod_pos fun j hj => (hm j hj).2.1
  have hz : 0 < rest r (u*x+v*y) := Finset.prod_pos fun j hj => (hm j hj).2.2.1
  have hl : u*log (rest r x) + v*log (rest r y) ≤ log (rest r (u*x+v*y)) := by
    unfold rest
    rw [log_prod (fun j hj => (hm j hj).1.ne'), log_prod (fun j hj => (hm j hj).2.1.ne'),
      log_prod (fun j hj => (hm j hj).2.2.1.ne'), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj => (hm j hj).2.2.2
  have hp := lt_min hx hy
  rw [← log_le_log_iff hp hz]
  refine le_trans ?_ hl
  conv_lhs => rw [← one_mul (log _),← he, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (log_le_log hp (min_le_left _ _)) hu)
    (mul_le_mul_of_nonneg_left (log_le_log hp (min_le_right _ _)) hv)

theorem factor_chord {x v : ℝ} (hx : |x| ≤ 18) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v^2 * factor x ≤ factor (v*x) := by
  rw [← factor_abs x, ← factor_abs (v*x),abs_mul,abs_of_nonneg hv]
  have ha := mul_nonneg (by positivity : 0 ≤ π/36) (abs_nonneg x)
  have hb : π/36*|x| ≤ π/2 :=
    (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ π/36)).trans_eq (by ring)
  have hc := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
    ⟨ha,hb.trans (half_le_self pi_pos.le)⟩ (sub_nonneg.mpr hv') hv (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero] at hc
  rw [factor,factor,← mul_pow,show π/36*(v*|x|) = v*(π/36*|x|) by ring]
  refine pow_le_pow_left₀ (mul_nonneg hv (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi ha (hb.trans (half_le_self pi_pos.le))))) ?_ 2
  linarith only [hc]

theorem factor_lower {x : ℝ} (hx : |x| ≤ 18) : (x/9)^2 ≤ factor x := by
  rw [← factor_abs x, factor, div_pow, ← sq_abs x, ← div_pow]
  have h := mul_le_sin (mul_nonneg (by positivity : 0 ≤ π/36) (abs_nonneg x))
    ((mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ π/36)).trans_eq (by ring))
  rw [show 2/π*(π/36*|x|) = |x|/18 by have := pi_pos; field_simp; ring] at h
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) 2

end Far
end
end TriangularVortexLattices.ExactCertificates
