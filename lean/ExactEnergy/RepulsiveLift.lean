import ExactEnergy.RepulsiveMinimum
import ExactCertificates.ShellLift
import ExactEnergy.RepulsiveGenerated
import Vortex.MultiError

/-!
# From two signed waves to the bilateral estimates

The signed sums determine a single physical Fourier pair. The two
normalized nonnegative residuals can therefore use the same correction
at the extra nodes. This construction supplies both the lower bound and
its converse for the two scaled profiles.
-/

noncomputable section
open SQ SQ.Torus Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real

namespace Vortex.Repulsive

variable {T : Torus} {K : ℕ} {s a d : ℝ}

def cap (d : ℝ) := 4 * nodeQ 1 * Real.exp (sigma d)

theorem cap_pos (d : ℝ) : 0 < cap d := by
  have h := nodeQ_first_pos
  unfold cap
  positivity

def upperAmplitude (d : ℝ) := nodeQ 1 * Real.exp (sigma d) / (sigma d/4 + 1)

def lowerAmplitude (d : ℝ) := nodeQ 1 * Real.exp (sigma d) / (21 * sigma d/20)

lemma sigma_ge_one (hd : 1 ≤ d) : 1 ≤ sigma d := by
  have hβ : beta ≤ 1 := Spectrum.beta_bounds.2
  have h : 1 ≤ d / beta := (one_le_div beta_pos).mpr (hβ.trans hd)
  change 1 ≤ π * (d / beta - 17/50)
  have h' := mul_le_mul Real.pi_gt_three.le (show (1:ℝ) - 17/50 ≤ d / beta - 17/50 by linarith)
    (by norm_num) Real.pi_pos.le
  linarith

theorem upperAmplitude_bounds (hd : 1 ≤ d) :
    0 < upperAmplitude d ∧ upperAmplitude d ≤ cap d := by
  have h := sigma_ge_one hd
  have hp := nodeQ_first_pos
  have hx := Real.exp_pos (sigma d)
  have hg : 0 < sigma d / 4 + 1 := by linarith
  refine ⟨div_pos (mul_pos hp hx) hg, ?_⟩
  exact (div_le_self (mul_pos hp hx).le (by linarith : 1 ≤ sigma d / 4 + 1)).trans
    (mul_le_mul_of_nonneg_right (by linarith : nodeQ 1 ≤ 4 * nodeQ 1) hx.le)

theorem lowerAmplitude_bounds (hd : 1 ≤ d) :
    0 < lowerAmplitude d ∧ lowerAmplitude d ≤ cap d := by
  have h := sigma_ge_one hd
  have hp := nodeQ_first_pos
  have hx := Real.exp_pos (sigma d)
  have hg : 0 < 21 * sigma d / 20 := by linarith
  refine ⟨div_pos (mul_pos hp hx) hg, ?_⟩
  exact (div_le_self (mul_pos hp hx).le (by linarith : 1 ≤ 21 * sigma d / 20)).trans
    (mul_le_mul_of_nonneg_right (by linarith : nodeQ 1 ≤ 4 * nodeQ 1) hx.le)

def target (d a : ℝ) (Y : ℝ → ℝ) (t : ℝ) := a * Real.exp (-sigma d*t) * Y t

lemma restore_target (d a : ℝ) (Y : ℝ → ℝ) (x : ℝ) :
    restore (target d a Y) x = a * multiProfile d Y x := by
  rw [restore_vortex,target,multiProfile,G,G]
  have he : -(π * (17/50*beta) * x) + -sigma d * (beta*x) = -(π*d*x) := by
    change -(π * (17/50*beta) * x) + -(π * (d / beta - 17/50)) * (beta*x) = _
    have hβ := beta_pos
    field_simp
    ring
  rw [← he,Real.exp_add]
  ring

/-- A normalized direct correction and its negative Fourier transform. -/
def Paired (X Y : ℝ → ℝ) : Prop :=
  ∃ R : RadialPair, Generated R ∧ (∀ x, restore X x = -R.f x) ∧ (∀ x, restore Y x = R.g x)

def scalePair (P : RadialPair) (b : ℝ) := linPair P P (b-1)

lemma Generated.scale {P : RadialPair} (h : Generated P) (b : ℝ) : Generated (scalePair P b) :=
  h.linear h (b-1)

lemma scalePair_f (P : RadialPair) (b x : ℝ) : (scalePair P b).f x = b * P.f x := by
  simp only [scalePair,linPair]
  ring

lemma scalePair_g (P : RadialPair) (b x : ℝ) : (scalePair P b).g x = b * P.g x := by
  simp only [scalePair,linPair]
  ring

lemma Paired.linear {X₁ X₂ Y₁ Y₂ : ℝ → ℝ} (h₁ : Paired X₁ Y₁) (h₂ : Paired X₂ Y₂) (p q : ℝ) :
    Paired (fun t => p * X₁ t + q * X₂ t) (fun t => p * Y₁ t + q * Y₂ t) := by
  obtain ⟨A,ga,hA,hA'⟩ := h₁
  obtain ⟨B,gb,hB,hB'⟩ := h₂
  refine ⟨linPair (scalePair A p) B q, (ga.scale p).linear gb q, fun x => ?_, fun x => ?_⟩
  · simp only [linPair,scalePair_f,← neg_eq_iff_eq_neg.mpr (hA x),
      ← neg_eq_iff_eq_neg.mpr (hB x),restore]
    ring
  · simp only [linPair,scalePair_g,← hA' x,← hB' x,restore]
    ring

/-- Formula (two) by half-sum and half-difference of the signed waves. -/
theorem paired_of_signed {M P : ℝ → ℝ} (R₁ R₂ : RadialPair)
    (g₁ : Generated R₁) (g₂ : Generated R₂)
    (hm : ∀ x, restore M x = R₁.f x + (-1) * R₁.g x)
    (hp : ∀ x, restore P x = R₂.f x + 1 * R₂.g x) :
    Paired (fun t => (M t + P t)/2) (fun t => (M t - P t)/2) := by
  let R := linPair (linPair R₁ R₁.swap (-1)) (linPair R₂ R₂.swap 1) 1
  have hg : Generated R := (g₁.linear g₁.swap (-1)).linear (g₂.linear g₂.swap 1) 1
  refine ⟨scalePair R (-1/2),hg.scale _,fun x => ?_,fun x => ?_⟩
  · rw [scalePair_f,show restore (fun t => (M t + P t)/2) x =
        (restore M x + restore P x)/2 by unfold restore; ring,hm,hp]
    simp only [R,linPair,RadialPair.swap]
    ring
  · rw [scalePair_g,show restore (fun t => (M t - P t)/2) x =
        (restore M x - restore P x)/2 by unfold restore; ring,hm,hp]
    simp only [R,linPair,RadialPair.swap]
    ring

/-- The physical amplitude and residual conditions before lifting from
positive interpolation nodes to genuine triangular shells. -/
def Certificate (d : ℝ) (Y : ℝ → ℝ) : Prop :=
  ∃ (a : ℝ) (R : RadialPair) (S₁ S₂ : ℝ → ℝ), Generated R ∧ 0 < a ∧ a ≤ cap d ∧
    AtNodes S₁ ∧ AtNodes S₂ ∧
    (∀ x, a * (multiProfile d Y x - R.f x) = restore S₁ x) ∧
    (∀ x, a * R.g x = restore S₂ x)

theorem certificate_of_paired {X Y Z : ℝ → ℝ} (ha : 0 < a) (ha' : a ≤ cap d)
    (h : Paired X Y) (h₁ : AtNodes (fun t => target d a Z t + X t)) (h₂ : AtNodes Y) :
    Certificate d Z := by
  obtain ⟨R,hg,hx,hy⟩ := h
  refine ⟨a,scalePair R a⁻¹,_,_,hg.scale _,ha,ha',h₁,h₂,fun x => ?_,fun x => ?_⟩
  · rw [scalePair_f, show restore (fun t => target d a Z t + X t) x =
        restore (target d a Z) x + restore X x by unfold restore; ring,
      restore_target,hx,mul_sub,mul_inv_cancel_left₀ ha.ne']
    ring
  · rw [scalePair_g,hy,mul_inv_cancel_left₀ ha.ne']

theorem Certificate.atShells {Y : ℝ → ℝ} (h : Certificate d Y) (I : FiniteInverse (-1)) :
    ∃ R : RadialPair, AtShells (fun x => multiProfile d Y x - R.f x) (stableMargin / cap d) ∧
      AtShells R.g (stableMargin / cap d) := by
  obtain ⟨a,R,S₁,S₂,_,ha,ha',h₁,h₂,he₁,he₂⟩ := h
  exact lift_bilateral I _ R S₁ S₂ h₁ h₂ ha ha' he₁ he₂

theorem Certificate.deficit {Y : ℝ → ℝ} (h : Certificate K Y) (I : FiniteInverse (-1))
    (X : Fin K → State T) (hK : 0 < K)
    (hi : MeasureTheory.Integrable (radialTest (multiProfile K Y)) (directMeasure X K)) :
    stableMargin / cap K * multiGap X ≤ multiDeficit X (multiProfile K Y) ∧
      (multiGap X = 0 → multiDeficit X (multiProfile K Y) = 0) := by
  obtain ⟨R,h₁,h₂⟩ := h.atShells I
  have hz (x : ℝ) (hx : 0 < x) (hn : ∃ n ∈ shells, beta*x = (n:ℝ)) :=
    And.intro (h₁.zero x hx hn) (h₂.zero x hx hn)
  exact ⟨bilateral_lower X hK _ R hi hz (fun x hx => ⟨h₁.lower x hx,h₂.lower x hx⟩),
    bilateral_zero X hK _ R hi hz⟩

/-- Certificate (B) as a pair of physical profiles with a common bound. -/
def Both (d : ℝ) :=
  ∀ s, 0 < s → s < 1 → Certificate d (TPlus s) ∧ Certificate d (TMinus s)

lemma Both.plus (h : Both K) (I : FiniteInverse (-1)) (X : Fin K → State T)
    (hK : 0 < K) (hs : 0 < s) (hs' : s < 1) :
    stableMargin / cap K * multiGap X ≤ multiDeficit X (multiProfile K (TPlus s)) ∧
      (multiGap X = 0 → multiDeficit X (multiProfile K (TPlus s)) = 0) :=
  (h s hs hs').1.deficit I X hK (integrable_multiProfile_TPlus X hK hs hs')

lemma Both.minus (h : Both K) (I : FiniteInverse (-1)) (X : Fin K → State T)
    (hK : 0 < K) (hs : 0 < s) (hs' : s < 1) :
    stableMargin / cap K * multiGap X ≤ multiDeficit X (multiProfile K (TMinus s)) ∧
      (multiGap X = 0 → multiDeficit X (multiProfile K (TMinus s)) = 0) :=
  (h s hs hs').2.deficit I X hK (integrable_multiProfile_TMinus X hK hs hs')

/-- The explicit full-coupling stability inequality (multierror). -/
theorem Both.error (h : Both K) (I : FiniteInverse (-1))
    (X : Fin K → State T) (hK : 0 < K) (ha : 0 ≤ a)
    {b : ℝ} (hb₀ : bMinus a K ≤ b) (hb₁ : b ≤ bPlus a K) :
    stableMargin * (K:ℝ)^2 * windowCoefficient a K b / cap K * multiGap X ≤
      multiEnergy a b 1 X - (K:ℝ)^2 * theta triTorus (fun x => w a b (K*x)) := by
  have he := integrate_multiGap X hK ha hb₀ hb₁
    (fun _ hs hs' => (h.plus I X hK hs hs').1)
    (fun _ hs hs' => (h.minus I X hK hs hs').1)
  exact le_trans (by ring_nf; exact le_rfl) he

/-- The minimum and classification using just the two scalar shell bounds
and the two pointwise normalized Fourier certificates. -/
theorem Both.minimum (h : Both K) (I : FiniteInverse (-1))
    (hK : 0 < K) (hn : EisensteinNorm K) (ha : 0 ≤ a)
    {b α : ℝ} (hb₀ : bMinus a K ≤ b) (hb₁ : b ≤ bPlus a K) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hu : ∀ {S : Torus} (u : State S) t, 0 < t → t < 1 →
      stableMargin * shellGap u ≤ deficit u (profile (U t)))
    (hw : ∀ {S : Torus} (u : State S) t, 0 < t → t < 1 →
      stableMargin * shellGap u ≤ deficit u (profile (W t))) :
    IsLeast (allMultiEnergies K a b α) (interEnergy K a b α) ∧
    (∀ (S : Torus) (X : Fin K → State S),
      multiEnergy a b α X = interEnergy K a b α ↔ RepulsiveConditions α X) ∧
    (∀ (S : Torus) (X : Fin K → State S),
      Interlaced X → multiEnergy a b α X = interEnergy K a b α) ∧
    ((K = 3 ∨ K = 4 ∨ K = 7) → 0 < α → α < 1 → ∀ (S : Torus) (X : Fin K → State S),
      multiEnergy a b α X = interEnergy K a b α ↔ Interlaced X) := by
  have hc : 0 < stableMargin := by norm_num [stableMargin]
  exact repulsive_minimum_of_gaps hK hn ha hb₀ hb₁ hα hα' hc (div_pos hc (cap_pos _)) hu hw
    (fun X _ hs hs' => (h.plus I X hK hs hs').1)
    (fun X _ hs hs' => (h.minus I X hK hs hs').1)
    (fun X hz _ hs hs' => (h.plus I X hK hs hs').2 hz)
    (fun X hz _ hs hs' => (h.minus I X hK hs hs').2 hz)

end Vortex.Repulsive
end
