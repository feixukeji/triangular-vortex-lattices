import ExactCertificates.ShellLift

/-!
# Interpolation bounds on contact and smooth test deficits

The jet data are supported on the actual enlarged node set. The same
Taylor estimate applies to the Gaussian and every sufficiently regular
test with summable jets. It controls the absolute deficit on all tori.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open SQ SQ.Torus Vortex
open scoped Real Classical

namespace Interpolation

def cancelData (g : ℝ → ℝ) (n : ℤ) : ℝ := if n ∈ nodes then -g n else 0

def cancelNorm (g : ℝ → ℝ) := inputNorm (cancelData g) (cancelData (deriv g))

theorem cancelNorm_eq (g : ℝ → ℝ) (k : ℕ) :
    cancelNorm g k = if (k:ℤ) ∈ nodes then jetNorm k (g k) (deriv g k) else 0 := by
  by_cases h : (k:ℤ) ∈ nodes
  · simp only [cancelNorm, inputNorm, cancelData, h, ite_true, jetNorm, nodeJet,
      Int.cast_natCast, mul_neg, ← neg_add, abs_neg]
  · simp [cancelNorm, inputNorm, cancelData, h, jetNorm, nodeJet]

def estimate (g : ℝ → ℝ) (C : ℝ) := C / 2 + 40145 * 1380000 * ∑' k, cancelNorm g k

theorem estimate_pos (g : ℝ → ℝ) {C : ℝ} (hC : 0 < C) : 0 < estimate g C := by
  have ht : 0 ≤ ∑' k, cancelNorm g k := tsum_nonneg fun _ => jetNorm_nonneg _ _ _
  unfold estimate
  positivity

variable (I : FiniteInverse (-1))

include I in
theorem interpolate_negative (g : ℝ → ℝ) {C : ℝ}
    (hs : ContDiff ℝ 2 g) (hn : Summable (cancelNorm g))
    (hc : ∀ t, 0 ≤ t → |iteratedDeriv 2 g t| ≤ C) :
    ∃ (P : RadialPair) (L : ℝ → ℝ),
      (∀ x, corrected (restore g) 0 P x = restore L x) ∧
      (∀ n ∈ nodes, L n = 0 ∧ deriv L n = 0) ∧
      (∀ t : ℝ, 0 ≤ t → |L t| ≤ estimate g C * integerDist nodes t ^ 2) := by
  obtain ⟨P,F,_,hP,hF,hj,hb⟩ := interpolate (by norm_num : |(-1:ℝ)| = 1) I
    (cancelData g) (cancelData (deriv g)) hn
  have hs' : ContDiff ℝ 2 F := hF 2
  have hz (n : ℤ) (h : n ∈ nodes) : (g+F) n = 0 ∧ deriv (g+F) n = 0 := by
    obtain ⟨hv,hd⟩ := hj n h
    rw [deriv_add (hs.differentiable (by norm_num) _) (hs'.differentiable (by norm_num) _)]
    simp [Pi.add_apply, hv, hd, cancelData, h]
  refine ⟨P,g+F,?_,hz,?_⟩
  · intro x
    rw [corrected,restore_add,hP]
    ring
  intro t ht
  obtain ⟨n,h,he,_⟩ := stability_comparison ht
  have hbound (x : ℝ) (hx : 0 ≤ x) :
      |iteratedDeriv 2 (g+F) x| ≤ 2 * estimate g C := by
    rw [iteratedDeriv_add hs.contDiffAt hs'.contDiffAt]
    refine (abs_add_le _ _).trans ?_
    have h₁ := hb x hx
    change |iteratedDeriv 2 F x| / 2 ≤ 40145 * 1380000 * ∑' k, cancelNorm g k at h₁
    unfold estimate
    linarith only [hc x hx, h₁]
  have h' := stationary_taylor (F := g + F) (hs.add hs') (hz _ h).2 hbound (by exact_mod_cast h.1.le) ht
  rw [(hz _ h).1, sub_zero] at h'
  rw [he,sq_abs]
  exact h'

include I in
/-- The corrected series has a double zero at every positive triangular shell. -/
theorem deficit_estimate (g : ℝ → ℝ) {C : ℝ}
    (hs : ContDiff ℝ 2 g) (hn : Summable (cancelNorm g))
    (hc : ∀ t, 0 ≤ t → |iteratedDeriv 2 g t| ≤ C)
    (hp : ∀ {T : Torus} (v : State T), Summable (fun k => restore g (sk T k) * q v k))
    {T : Torus} (u : State T) :
    |deficit u (restore g)| ≤ estimate g C * nodeGap u := by
  obtain ⟨P,L,he,hz,hb⟩ := interpolate_negative I g hs hn hc
  have h := coregap u (restore g) 0 P hp (by
    rintro x _ ⟨n,h,he'⟩
    rw [he,restore_vortex,he',(hz _ (shells_subset_nodes h)).1,mul_zero])
  rw [zero_mul,sub_zero] at h
  have hsum := (summable_mul_q u (summable_nodeWeight T)).hasSum.mul_left (estimate g C)
  rw [← Real.norm_eq_abs]
  refine h.norm_le_of_bounded hsum ?_
  intro k
  by_cases hk : k = 0
  · simp [hk]
  have hx := sk_pos T hk
  rw [ite_eq_right hk, Real.norm_eq_abs, abs_mul, abs_of_nonneg (q_bounds u k).1, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (q_bounds u k).1
  rw [he, restore_vortex, abs_mul, abs_of_pos (G_pos _ _), nodeWeight, ite_eq_right hx.ne',
    mul_left_comm (estimate g C)]
  exact mul_le_mul_of_nonneg_left (hb _ (mul_pos beta_pos hx).le) (G_pos _ _).le

namespace Contact

def rate := π * (1/beta - 17/50)

theorem rate_gt_one : 1 < rate := by
  have h : 1 ≤ 1 / beta := (le_div_iff₀ beta_pos).mpr (by
    rw [one_mul]
    exact Spectrum.beta_bounds.2)
  unfold rate
  nlinarith [Real.pi_gt_three]

theorem rate_pos : 0 < rate := one_pos.trans rate_gt_one

def g (t : ℝ) := Real.exp (-rate*t)

theorem g_smooth : ContDiff ℝ 2 g := by unfold g; fun_prop

theorem g_deriv (t : ℝ) : HasDerivAt g (-rate * g t) t := by
  unfold g
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-rate)).exp

theorem g_second (t : ℝ) : iteratedDeriv 2 g t = rate^2 * g t := by
  rw [show (2:ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv g = fun x => -rate * g x from funext fun x => (g_deriv x).deriv,
    ((g_deriv t).const_mul (-rate)).deriv]
  ring

theorem g_curvature (t : ℝ) (ht : 0 ≤ t) : |iteratedDeriv 2 g t| ≤ rate^2 := by
  rw [g_second, g, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr rate_pos.le) ht))

theorem g_jet_bound (k : ℕ) :
    cancelNorm g k ≤ 42 * rate * Real.exp (1-rate)^k := by
  have hr := rate_pos
  rw [cancelNorm_eq]
  split
  next h =>
    have hj := jetNorm_bound h (g k) (deriv g k)
    rw [Int.cast_natCast] at hj
    refine hj.trans ?_
    have hg : 0 < g k := Real.exp_pos _
    rw [(g_deriv k).deriv, abs_mul, abs_neg, abs_of_pos hr, abs_of_pos hg,
      max_eq_right (le_mul_of_one_le_left hg.le rate_gt_one.le), g,
      ← Real.exp_nat_mul, show (k:ℝ)*(1-rate) = k + -rate*k by ring, Real.exp_add]
    exact le_of_eq (by ring)
  next => positivity

theorem g_sum : Summable (cancelNorm g) :=
  ((summable_geometric_of_lt_one (Real.exp_pos (1-rate)).le
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr rate_gt_one))).mul_left (42 * rate)).of_nonneg_of_le
      (fun _ => jetNorm_nonneg _ _ _) g_jet_bound

theorem restore_g : restore g = Vortex.G 1 := by
  funext x
  rw [restore_vortex, Vortex.G, g, ← Real.exp_add, Vortex.G, rate]
  congr 1
  have h := beta_pos
  field_simp
  ring

def M := estimate g (rate^2)

theorem M_pos : 0 < M := estimate_pos g (pow_pos rate_pos _)

include I in
theorem deficit_bound {T : Torus} (u : State T) :
    |deficit u (Vortex.G 1)| ≤ M * nodeGap u := by
  rw [← restore_g]
  exact deficit_estimate I g g_smooth g_sum g_curvature
    (fun v => by rw [restore_g]; exact summable_Gq v one_pos) u

include I in
theorem uniform_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ {T : Torus} (u : State T), |deficit u (Vortex.G 1)| ≤ c * nodeGap u :=
  ⟨M,M_pos,fun u => deficit_bound I u⟩

end Contact
end Interpolation
end
end TriangularVortexLattices.ExactCertificates
