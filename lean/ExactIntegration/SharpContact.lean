import ExactIntegration.SharpInverse
import ExactFourier.StabilityConclusion

/-!
# The contact constant in §6.2

The second derivative of the normalized contact Gaussian reaches its
maximum at zero. Correcting its jets with the negative interpolation
operator gives the stated constant in the contact comparison.
-/

noncomputable section
open SQ SQ.Torus Vortex
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace TriangularVortexLattices.ExactCertificates.Interpolation.Contact

set_option maxHeartbeats 650000

/-- The constant M_g from the control of the contact deficit. -/
def sharpM : ℝ := rate^2 / 2 + 40145 * 424000 * ∑' k, cancelNorm g k

theorem sharpM_pos : 0 < sharpM := by
  have hr := rate_pos
  have hn : 0 ≤ ∑' k, cancelNorm g k := tsum_nonneg fun _ => jetNorm_nonneg _ _ _
  unfold sharpM
  positivity

theorem sharpM_eq :
    sharpM = sSup ((fun t => |iteratedDeriv 2 g t|) '' Set.Ici (0:ℝ)) / 2 +
      40145 * 424000 * ∑' k : ℕ, if (k:ℤ) ∈ nodes then jetNorm k (g k) (deriv g k) else 0 := by
  have h : IsGreatest ((fun t => |iteratedDeriv 2 g t|) '' Set.Ici (0:ℝ)) (rate^2) := by
    refine ⟨⟨0,Set.mem_Ici.mpr le_rfl,?_⟩,?_⟩
    · change |iteratedDeriv 2 g 0| = rate^2
      rw [g_second]
      simp [g, abs_of_nonneg (sq_nonneg rate)]
    · rintro _ ⟨t,ht,rfl⟩
      exact g_curvature t ht
  rw [h.csSup_eq,sharpM]
  simp_rw [cancelNorm_eq]

private theorem correction (h : NegativeEnclosure) (I : FiniteInverse (-1)) :
    ∃ P : RadialPair,
      (∀ x : ℝ, 0 < x → (∃ n ∈ shells, beta*x = (n:ℝ)) → corrected (Vortex.G 1) 0 P x = 0) ∧
      ∀ x : ℝ, 0 < x → |corrected (Vortex.G 1) 0 P x| ≤ sharpM * nodeWeight x := by
  obtain ⟨P,F,hP,hF,hj,hb⟩ := interpolate_minus h I
    (cancelData g) (cancelData (deriv g)) g_sum
  have hs : ContDiff ℝ 2 F := hF 2
  have hz (n : ℤ) (hn : n ∈ nodes) : (g+F) n = 0 ∧ deriv (g+F) n = 0 := by
    obtain ⟨hv,hd⟩ := hj n hn
    rw [deriv_add (g_smooth.differentiable (by norm_num) _) (hs.differentiable (by norm_num) _)]
    simp [Pi.add_apply, hv, hd, cancelData, hn]
  have he (x : ℝ) : corrected (Vortex.G 1) 0 P x = restore (g+F) x := by
    rw [corrected,restore_add,hP,restore_g]
    ring
  refine ⟨P,?_,?_⟩
  · rintro x _ ⟨n,hn,he'⟩
    rw [he,restore_vortex,he',(hz _ (shells_subset_nodes hn)).1,mul_zero]
  intro x hx
  have ht := (mul_pos beta_pos hx).le
  obtain ⟨n,hn,he',_⟩ := stability_comparison ht
  have hd (s : ℝ) (hs' : 0 ≤ s) : |iteratedDeriv 2 (g+F) s| ≤ 2 * sharpM := by
    rw [iteratedDeriv_add g_smooth.contDiffAt hs.contDiffAt]
    refine (abs_add_le _ _).trans ?_
    have h₁ := hb s hs'
    change |iteratedDeriv 2 F s| / 2 ≤ 40145 * 424000 * ∑' k, cancelNorm g k at h₁
    unfold sharpM
    linarith only [g_curvature s hs', h₁]
  have hh := stationary_taylor (F := g+F) (g_smooth.add hs) (hz _ hn).2 hd
    (by exact_mod_cast hn.1.le) ht
  rw [(hz _ hn).1,sub_zero] at hh
  rw [he,restore_vortex,abs_mul,abs_of_pos (G_pos _ _),nodeWeight,ite_eq_right hx.ne',
    mul_left_comm sharpM,he',sq_abs]
  exact mul_le_mul_of_nonneg_left hh (G_pos _ _).le

theorem sharp_deficit (h : NegativeEnclosure) (I : FiniteInverse (-1)) {T : Torus} (u : State T) :
    |deficit u (Vortex.G 1)| ≤ sharpM * nodeGap u := by
  obtain ⟨P,hz,hb⟩ := correction h I
  have hs := coregap u (Vortex.G 1) 0 P (fun v => summable_Gq v one_pos) hz
  rw [zero_mul,sub_zero] at hs
  have hsum := (summable_mul_q u (summable_nodeWeight T)).hasSum.mul_left sharpM
  rw [← Real.norm_eq_abs]
  refine hs.norm_le_of_bounded hsum ?_
  intro k
  by_cases hk : k = 0
  · simp [hk]
  rw [ite_eq_right hk,Real.norm_eq_abs,abs_mul,abs_of_nonneg (q_bounds u k).1,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb _ (sk_pos T hk)) (q_bounds u k).1

end TriangularVortexLattices.ExactCertificates.Interpolation.Contact

namespace Vortex.Repulsive.SingleChecks
variable {I : FiniteInverse (-1)} {T : Torus} {a b : ℝ}

theorem sharp_contact_bound (h : SingleChecks I) (hm : NegativeEnclosure)
    (ha : 0 ≤ a) (hb : b ≤ b₁ a) (u : State T) :
    0 ≤ deficit u (G 1) ∧ deficit u (G 1) ≤ Contact.sharpM / (epsilon₀ * gapCoefficient a b) *
      (energy a b u - theta triTorus (w a b)) := by
  have hp : 0 < epsilon₀ * gapCoefficient a b :=
    mul_pos (by norm_num [epsilon₀]) (gap_coefficient_pos ha hb)
  refine ⟨(h.contact_bound ha hb u).1,?_⟩
  apply ((le_abs_self _).trans (Contact.sharp_deficit hm I u)).trans
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr
    (by rw [mul_comm]; exact h.node_estimate ha hb u)) Contact.sharpM_pos.le

/-- The contact comparison in terms of the density on the original cell. -/
theorem contact_cell_average (h : SingleChecks I) (hm : NegativeEnclosure)
    (ha : 0 ≤ a) (hb : b ≤ b₁ a) (u : State T) :
    let d := cellAvg T.ω (fun z => density u z ^ 2) - theta triTorus (G 1)
    0 ≤ d ∧ d ≤ Contact.sharpM / (epsilon₀ * gapCoefficient a b) *
      (energy a b u - theta triTorus (w a b)) := by
  simpa only [deficit,contact_parseval,sq] using h.sharp_contact_bound hm ha hb u

end Vortex.Repulsive.SingleChecks
end
