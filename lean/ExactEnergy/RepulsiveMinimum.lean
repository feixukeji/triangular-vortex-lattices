import ExactEnergy.RepulsiveWindow
import ExactEnergy.Repulsive
import Vortex.MultiGap

/-!
# The repulsive minimum and equality cases from rational estimates

The two endpoint estimates are independent. The individual estimate
continues up to b₁ and does not need any restriction on the number of
components. The full-coupling estimate uses just the two scaled profiles.
Within the open coupling interval both equality conditions are necessary.
-/

noncomputable section
open SQ SQ.Torus Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open scoped Real

namespace Vortex

variable {T : Torus} {K : ℕ} {a b α c d : ℝ}

/-- The individual endpoint, with only scalar profile hypotheses. -/
theorem repulsive_zero_of_gaps (X : Fin K → State T) (ha : 0 ≤ a) (hb : b ≤ b₁ a)
    (hc : 0 < c)
    (hu : ∀ i t, 0 < t → t < 1 → c * shellGap (X i) ≤ deficit (X i) (profile (U t)))
    (hw : ∀ i t, 0 < t → t < 1 → c * shellGap (X i) ≤ deficit (X i) (profile (W t))) :
    K * theta triTorus (w a b) ≤ multiEnergy a b 0 X ∧
      (multiEnergy a b 0 X = K * theta triTorus (w a b) ↔ ∀ i, Triangular (X i)) := by
  have hg : 0 < gapCoefficient a b := gap_coefficient_pos ha hb
  have h (i : Fin K) := integrate_gap (X i) ha hb (hu i) (hw i)
  have hn (i : Fin K) : 0 ≤ energy a b (X i) - theta triTorus (w a b) :=
    (mul_nonneg hg.le (mul_nonneg hc.le (shellGap_nonneg _))).trans (h i)
  have hz (i : Fin K) : energy a b (X i) - theta triTorus (w a b) = 0 ↔ Triangular (X i) := by
    constructor
    · intro he
      by_contra hh
      exact (mul_pos hg (mul_pos hc ((shellGap_pos_iff _).mpr hh))).not_ge ((h i).trans_eq he)
    · exact fun ht => sub_eq_zero.mpr (triangular_energy a b _ ht)
  have hs : multiEnergy a b 0 X - K * theta triTorus (w a b) =
      ∑ i, (energy a b (X i) - theta triTorus (w a b)) := by
    rw [multiEnergy_zero X ha,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  rw [← sub_nonneg,← sub_eq_zero,hs]
  refine ⟨Finset.sum_nonneg (fun i _ => hn i), ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)]
  simp only [Finset.mem_univ,forall_true_left,hz]

/-- The total-density endpoint, with only the scaled profile hypotheses. -/
theorem repulsive_one_of_gaps (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a)
    (hb₀ : bMinus a K ≤ b) (hb₁ : b ≤ bPlus a K) (hd : 0 < d)
    (hp : ∀ t, 0 < t → t < 1 → d * multiGap X ≤ multiDeficit X (multiProfile K (TPlus t)))
    (hm : ∀ t, 0 < t → t < 1 → d * multiGap X ≤ multiDeficit X (multiProfile K (TMinus t)))
    (hzp : multiGap X = 0 → ∀ t, 0 < t → t < 1 →
      multiDeficit X (multiProfile K (TPlus t)) = 0)
    (hzm : multiGap X = 0 → ∀ t, 0 < t → t < 1 →
      multiDeficit X (multiProfile K (TMinus t)) = 0) :
    (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x)) ≤ multiEnergy a b 1 X ∧
      (multiEnergy a b 1 X = (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x)) ↔
        SameOrthogonal X ∧ DirectShells X ∧ MixedShells X) := by
  have hk : (0:ℝ) < K := by positivity
  have hg := mul_pos (sq_pos_of_pos hk) (windowCoefficient_pos ha hk hb₀ hb₁)
  have hi := integrate_multiGap X hK ha hb₀ hb₁ hp hm
  have hn := mul_nonneg hg.le (mul_nonneg hd.le (multiGap_nonneg X hK))
  refine ⟨sub_nonneg.mp (hn.trans hi),?_⟩
  rw [← multiGap_eq_zero X hK]
  constructor
  · intro he
    rw [he,sub_self] at hi
    have hz := (mul_eq_zero.mp (le_antisymm hi hn)).resolve_left hg.ne'
    exact (mul_eq_zero.mp hz).resolve_left hd.ne'
  · exact fun hz => multiEnergy_eq_of_profiles_zero X hK ha b (hzp hz) (hzm hz)

/-- The spectral conditions at either endpoint and in the interior. -/
def RepulsiveConditions (α : ℝ) (X : Fin K → State T) :=
  (α < 1 → ∀ i, Triangular (X i)) ∧
  (0 < α → SameOrthogonal X ∧ DirectShells X ∧ MixedShells X)

theorem repulsiveConditions_iff_interlaced (X : Fin K → State T)
    (hK : K = 3 ∨ K = 4 ∨ K = 7) (hα : 0 < α) (hα' : α < 1) :
    RepulsiveConditions α X ↔ Interlaced X := by
  constructor
  · intro h
    exact interlaced_of_shells X hK (h.1 hα') ((h.2 hα).2.1.total (by omega))
  · exact fun h => ⟨fun _ => h.triangular,fun _ => h.conditions⟩

theorem repulsive_of_endpoints (X : Fin K → State T) (ha : 0 ≤ a)
    (hα : 0 ≤ α) (hα' : α ≤ 1)
    (h₀ : K * theta triTorus (w a b) ≤ multiEnergy a b 0 X ∧
      (multiEnergy a b 0 X = K * theta triTorus (w a b) ↔ ∀ i, Triangular (X i)))
    (h₁ : (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x)) ≤ multiEnergy a b 1 X ∧
      (multiEnergy a b 1 X = (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x)) ↔
        SameOrthogonal X ∧ DirectShells X ∧ MixedShells X)) :
    interEnergy K a b α ≤ multiEnergy a b α X ∧
    (multiEnergy a b α X = interEnergy K a b α ↔ RepulsiveConditions α X) := by
  have hn₀ := mul_nonneg (sub_nonneg.mpr hα') (sub_nonneg.mpr h₀.1)
  have hn₁ := mul_nonneg hα (sub_nonneg.mpr h₁.1)
  have he : multiEnergy a b α X - interEnergy K a b α =
      (1-α) * (multiEnergy a b 0 X - K * theta triTorus (w a b)) +
      α * (multiEnergy a b 1 X - (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x))) := by
    rw [multiEnergy_affine X ha,multiEnergy_zero X ha,interEnergy]
    ring
  rw [← sub_nonneg,← sub_eq_zero,he]
  refine ⟨add_nonneg hn₀ hn₁,?_⟩
  rw [add_eq_zero_iff_of_nonneg hn₀ hn₁]
  constructor
  · rintro ⟨hz₀,hz₁⟩
    exact ⟨fun ht => h₀.2.mp (sub_eq_zero.mp
      ((mul_eq_zero.mp hz₀).resolve_left (sub_pos.mpr ht).ne')),
      fun ht => h₁.2.mp (sub_eq_zero.mp ((mul_eq_zero.mp hz₁).resolve_left ht.ne'))⟩
  · intro h
    constructor
    · rcases hα'.eq_or_lt with he|ht
      · rw [he,sub_self,zero_mul]
      rw [h₀.2.mpr (h.1 ht),sub_self,mul_zero]
    · rcases hα.eq_or_lt with he|ht
      · rw [← he,zero_mul]
      rw [h₁.2.mpr (h.2 ht),sub_self,mul_zero]

/-- The individual endpoint extends throughout b ≤ b₁. Every number of
components is allowed, and the constant triangular tuple attains it. -/
theorem repulsive_zero_minimum_of_gaps (K : ℕ) (ha : 0 ≤ a) (hb : b ≤ b₁ a) (hc : 0 < c)
    (hu : ∀ {S : Torus} (u : State S) t, 0 < t → t < 1 →
      c * shellGap u ≤ deficit u (profile (U t)))
    (hw : ∀ {S : Torus} (u : State S) t, 0 < t → t < 1 →
      c * shellGap u ≤ deficit u (profile (W t))) :
    IsLeast (allMultiEnergies K a b 0) (K * theta triTorus (w a b)) ∧
    ∀ (S : Torus) (X : Fin K → State S),
      multiEnergy a b 0 X = K * theta triTorus (w a b) ↔ ∀ i, Triangular (X i) := by
  have h {S : Torus} (X : Fin K → State S) :=
    repulsive_zero_of_gaps X ha hb hc (fun i => hu (X i)) (fun i => hw (X i))
  refine ⟨⟨?_,?_⟩,fun _ X => (h X).2⟩
  · obtain ⟨u⟩ := state_nonempty triTorus
    exact ⟨_, fun _ => u, (h _).2.mpr (fun _ => triangular_on_triTorus u)⟩
  · rintro _ ⟨S,X,rfl⟩
    exact (h X).1

/-- Full coupling only uses the two scaled profiles. An orthonormal basis
on the triangular cell realizes the bound for every positive K. -/
theorem repulsive_one_minimum_of_gaps (hK : 0 < K) (ha : 0 ≤ a)
    (hb₀ : bMinus a K ≤ b) (hb₁ : b ≤ bPlus a K) (hd : 0 < d)
    (hp : ∀ {S : Torus} (X : Fin K → State S) t, 0 < t → t < 1 →
      d * multiGap X ≤ multiDeficit X (multiProfile K (TPlus t)))
    (hm : ∀ {S : Torus} (X : Fin K → State S) t, 0 < t → t < 1 →
      d * multiGap X ≤ multiDeficit X (multiProfile K (TMinus t)))
    (hzp : ∀ {S : Torus} (X : Fin K → State S), multiGap X = 0 → ∀ t, 0 < t → t < 1 →
      multiDeficit X (multiProfile K (TPlus t)) = 0)
    (hzm : ∀ {S : Torus} (X : Fin K → State S), multiGap X = 0 → ∀ t, 0 < t → t < 1 →
      multiDeficit X (multiProfile K (TMinus t)) = 0) :
    IsLeast (allMultiEnergies K a b 1) ((K:ℝ)^2 * theta triTorus (fun x => w a b (K*x))) ∧
    ∀ (S : Torus) (X : Fin K → State S),
      multiEnergy a b 1 X = (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x)) ↔
        SameOrthogonal X ∧ DirectShells X ∧ MixedShells X := by
  have h {S : Torus} (X : Fin K → State S) :=
    repulsive_one_of_gaps X hK ha hb₀ hb₁ hd (hp X) (hm X) (hzp X) (hzm X)
  refine ⟨⟨?_,?_⟩,fun _ X => (h X).2⟩
  · obtain ⟨u⟩ := state_nonempty (triFlux hK)
    obtain ⟨e,_⟩ := exists_orbit_basis u.phase
    exact ⟨_, basisTuple e,triFlux_endpoint e a b⟩
  · rintro _ ⟨S,X,rfl⟩
    exact (h X).1

/-- The sharp repulsive minimum, all equality conditions and the geometric
classification for K = 3, 4, 7, given the four rational profile estimates
and exact vanishing for the two scaled profiles. -/
theorem repulsive_minimum_of_gaps (hK : 0 < K) (hn : EisensteinNorm K) (ha : 0 ≤ a)
    (hb₀ : bMinus a K ≤ b) (hb₁ : b ≤ bPlus a K) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hc : 0 < c) (hd : 0 < d)
    (hu : ∀ {S : Torus} (u : State S) t, 0 < t → t < 1 →
      c * shellGap u ≤ deficit u (profile (U t)))
    (hw : ∀ {S : Torus} (u : State S) t, 0 < t → t < 1 →
      c * shellGap u ≤ deficit u (profile (W t)))
    (hp : ∀ {S : Torus} (X : Fin K → State S) t, 0 < t → t < 1 →
      d * multiGap X ≤ multiDeficit X (multiProfile K (TPlus t)))
    (hm : ∀ {S : Torus} (X : Fin K → State S) t, 0 < t → t < 1 →
      d * multiGap X ≤ multiDeficit X (multiProfile K (TMinus t)))
    (hzp : ∀ {S : Torus} (X : Fin K → State S), multiGap X = 0 → ∀ t, 0 < t → t < 1 →
      multiDeficit X (multiProfile K (TPlus t)) = 0)
    (hzm : ∀ {S : Torus} (X : Fin K → State S), multiGap X = 0 → ∀ t, 0 < t → t < 1 →
      multiDeficit X (multiProfile K (TMinus t)) = 0) :
    IsLeast (allMultiEnergies K a b α) (interEnergy K a b α) ∧
    (∀ (S : Torus) (X : Fin K → State S),
      multiEnergy a b α X = interEnergy K a b α ↔ RepulsiveConditions α X) ∧
    (∀ (S : Torus) (X : Fin K → State S),
      Interlaced X → multiEnergy a b α X = interEnergy K a b α) ∧
    ((K = 3 ∨ K = 4 ∨ K = 7) → 0 < α → α < 1 → ∀ (S : Torus) (X : Fin K → State S),
      multiEnergy a b α X = interEnergy K a b α ↔ Interlaced X) := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hb := hb₁.trans (bPlus_lt_b₁ ha hk).le
  have h {S : Torus} (X : Fin K → State S) := repulsive_of_endpoints X ha hα hα'
    (repulsive_zero_of_gaps X ha hb hc (fun i => hu (X i)) (fun i => hw (X i)))
    (repulsive_one_of_gaps X hK ha hb₀ hb₁ hd (hp X) (hm X) (hzp X) (hzm X))
  refine ⟨⟨?_,?_⟩,fun _ X => (h X).2,fun _ X => interlaced_energy ha b α X,?_⟩
  · obtain ⟨S,X,hX⟩ := exists_interlaced hK hn
    exact ⟨S,X,interlaced_energy ha b α X hX⟩
  · rintro _ ⟨S,X,rfl⟩
    exact (h X).1
  · intro hsmall h₀ h₁ S X
    exact (h X).2.trans (repulsiveConditions_iff_interlaced X hsmall h₀ h₁)

end Vortex
end
