import ExactEnergy.AttractiveThreshold
import Vortex.GapRigidity
import Vortex.Decomposition

/-!
# The pairwise cost of the attractive correction

The transform of the correction is nonnegative on every shifted lattice
and bounded by the scalar node weight. Its cost is therefore charged to
each component at most K-1 times. The corrected difference term vanishes
exactly for identical densities.
-/

open SQ SQ.Torus MeasureTheory Set Filter Topology
open TriangularVortexLattices TriangularVortexLattices.ExactCertificates
open scoped Real ComplexConjugate
noncomputable section
namespace Vortex.Attractive

variable {K : ℕ} {T : Torus} {a b α : ℝ}

theorem mixed_positive (u v : State T) :
    ∃ m : ℝ, 0 ≤ m ∧ HasSum
      (fun k : Label => correction.f (sk T k) * (PA u.u v.u k).re) m := by
  obtain ⟨κ,hκ,h⟩ := pairing u v
  obtain ⟨hf,_,he⟩ := h correction
  have hs := hf.hasSum
  rw [he] at hs
  refine ⟨∑' k : Label, correction.g (‖κ + T.ak k‖ ^ 2) * ‖A12 κ hκ u.u v.u k‖ ^ 2,
    tsum_nonneg (fun k => mul_nonneg (correction_g_nonneg _)
    (sq_nonneg ‖A12 κ hκ u.u v.u k‖)), ?_⟩
  simpa only [Complex.re_ofReal_mul,Complex.ofReal_re] using Complex.hasSum_re hs

theorem diagonal_correction (u : State T) :
    HasSum (fun k : Label => correction.f (sk T k) * q u k) (spectrum u correction.g) := by
  rw [← diagonal_pairing u correction]
  exact (summable_mul_q u (summable_radial_ak correction.decay_f)).hasSum

lemma diagonal_cost (u : State T) : spectrum u correction.g ≤ 125 * nodeGap u := by
  rw [spectrum,nodeGap,spectrum,← tsum_mul_left]
  refine (summable_mul_q u (summable_radial_ak correction.decay_g)).tsum_le_tsum ?_
    ((summable_mul_q u (summable_nodeWeight T)).mul_left _)
  intro k
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (correction_g_le (sk_nonneg T k)) (q_bounds u k).1

lemma pairPower_expand (u v : State T) (k : Label) :
    pairPower u v k = q u k + q v k - 2 * (PA u.u v.u k).re := by
  simp only [pairPower,q,Complex.sq_norm,Complex.normSq_sub,PA]

def penalty (a b α : ℝ) (K : ℕ) (u v : State T) :=
  ∑' k : Label, (w a b (sk T k) + tau a K α * correction.f (sk T k)) * pairPower u v k

theorem penalty_identity (u v : State T) (ha : 0 ≤ a) (b α : ℝ) (K : ℕ) :
    ∃ m : ℝ, 0 ≤ m ∧ HasSum
      (fun k : Label => (w a b (sk T k) + tau a K α * correction.f (sk T k)) * pairPower u v k)
      (pairEnergy a b u v + tau a K α *
        (spectrum u correction.g + spectrum v correction.g - 2 * m)) := by
  obtain ⟨m,hm,he⟩ := mixed_positive u v
  refine ⟨m,hm,?_⟩
  have h := ((diagonal_correction u).add (diagonal_correction v)).sub (he.mul_left 2)
  refine ((summable_pairEnergy u v ha b).hasSum.add (h.mul_left (tau a K α))).congr_fun
    fun k => ?_
  rw [pairPower_expand]
  ring

lemma penalty_nonneg (u v : State T) (ha : 0 ≤ a) (hk : 0 < kappa K α)
    (hb : b ≤ threshold a K α) : 0 ≤ penalty a b α K u v :=
  tsum_nonneg (fun k => mul_nonneg (corrected_weight_pos ha hk hb (sk_nonneg T k)).le
    (sq_nonneg _))

lemma penalty_zero_iff (u v : State T) (ha : 0 ≤ a) (hk : 0 < kappa K α)
    (hb : b ≤ threshold a K α) : penalty a b α K u v = 0 ↔ density u = density v := by
  rw [density_eq_iff_A]
  constructor
  · intro he k
    by_contra hn
    obtain ⟨_,_,hs⟩ := penalty_identity u v ha b α K
    have h : 0 < penalty a b α K u v := hs.summable.tsum_pos
      (fun l => mul_nonneg (corrected_weight_pos ha hk hb (sk_nonneg T l)).le (sq_nonneg _)) k
      (mul_pos (corrected_weight_pos ha hk hb (sk_nonneg T k))
        (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2))
    exact h.ne' he
  · intro h
    simp [penalty,pairPower,h]

lemma penalty_cost (u v : State T) (ha : 0 ≤ a) (hk : 0 < kappa K α) (b : ℝ) :
    penalty a b α K u v ≤ pairEnergy a b u v + 125 * tau a K α * (nodeGap u + nodeGap v) := by
  obtain ⟨m,hm,he⟩ := penalty_identity u v ha b α K
  rw [penalty,he.tsum_eq]
  refine add_le_add_right ?_ _
  rw [mul_comm 125,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [diagonal_cost u,diagonal_cost v]) (tau_pos ha hk).le

def totalPenalty (a b α : ℝ) (U : Fin K → State T) :=
  ∑ i, ∑ j, penalty a b α K (U i) (U j)

lemma totalPenalty_nonneg (U : Fin K → State T) (ha : 0 ≤ a) (hk : 0 < kappa K α)
    (hb : b ≤ threshold a K α) : 0 ≤ totalPenalty a b α U :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => penalty_nonneg _ _ ha hk hb))

lemma totalPenalty_zero_iff (U : Fin K → State T) (ha : 0 ≤ a) (hk : 0 < kappa K α)
    (hb : b ≤ threshold a K α) : totalPenalty a b α U = 0 ↔ Coincident U := by
  rw [totalPenalty,Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => penalty_nonneg _ _ ha hk hb))]
  simp only [Finset.mem_univ,forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => penalty_nonneg _ _ ha hk hb),
    penalty_zero_iff _ _ ha hk hb, Coincident]

theorem totalPenalty_cost (U : Fin K → State T) (ha : 0 ≤ a) (hk : 0 < kappa K α) (b : ℝ) :
    totalPenalty a b α U ≤ (∑ i, ∑ j, pairEnergy a b (U i) (U j)) +
      125 * tau a K α * (2 * ((K : ℝ) - 1) * (∑ i, nodeGap (U i))) := by
  have he (i j : Fin K) :
      penalty a b α K (U i) (U j) ≤ pairEnergy a b (U i) (U j) +
        125 * tau a K α * (nodeGap (U i) + nodeGap (U j) -
          2 * (if j = i then nodeGap (U i) else 0)) := by
    by_cases h : j = i
    · subst j
      rw [pairEnergy_self, show penalty a b α K (U i) (U i) = 0 by simp [penalty,pairPower],
        ite_eq_left rfl]
      exact le_of_eq (by ring)
    · rw [ite_eq_right h,mul_zero,sub_zero]
      exact penalty_cost _ _ ha hk _
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => he i j))).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

theorem correction_budget (ha : 0 ≤ a) (hK : 1 < K) (hlo : criticalAlpha K < α)
    (hhi : α < 0) :
    |α| * 125 * tau a K α * ((K:ℝ) - 1) ≤
      cAlpha K α * (delta a (cutoff K α) / 4 * epsilon₀) := by
  have hk := kappa_pos hK hlo hhi
  have hc : 0 < cAlpha K α := (cAlpha_critical hK).symm.trans_lt (cAlpha_strictMono hK hlo)
  have hd := delta_pos ha (cutoff_pos hk)
  rw [tau,epsilon₀]
  linarith only [mul_pos hc hd,mul_le_mul_of_nonneg_right (kappa_budget hK hhi) hd.le]

end Vortex.Attractive
end
