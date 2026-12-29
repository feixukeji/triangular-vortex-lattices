import ExactEnergy.RepulsiveLarge

/-!
# The finite approximation in the two Fourier signs

Here the 74 coefficients are obtained by applying the exact inverse to
the negative of the prescribed jets. The signed wave is also a finite
sum of the normalized columns, with the same coefficients as the matrix.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive

variable {σ : ℝ} {X Y : ℝ → ℝ}

structure Signed (σ : ℝ) (X : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 X
  pair : ∃ R : RadialPair, Generated R ∧ ∀ x, restore X x = R.f x + σ * R.g x

lemma Signed.add (hx : Signed σ X) (hy : Signed σ Y) : Signed σ (X + Y) := by
  obtain ⟨A,ga,ha⟩ := hx.pair
  obtain ⟨B,gb,hb⟩ := hy.pair
  refine ⟨hx.smooth.add hy.smooth,linPair A B 1,ga.linear gb 1,fun x => ?_⟩
  rw [restore_add,ha,hb]
  simp only [linPair]
  ring

lemma Signed.scale (hx : Signed σ X) (a : ℝ) : Signed σ (fun t => a * X t) := by
  obtain ⟨A,ga,ha⟩ := hx.pair
  refine ⟨contDiff_const.mul hx.smooth,scalePair A a,ga.scale _,fun x => ?_⟩
  rw [show restore (fun t => a * X t) x = a * restore X x by unfold restore; ring,
    ha,scalePair_f,scalePair_g]
  ring

lemma Signed.paired (hx : Signed (-1) X) (hy : Signed 1 Y) :
    Paired (fun t => (X t + Y t)/2) (fun t => (X t - Y t)/2) := by
  obtain ⟨A,ga,ha⟩ := hx.pair
  obtain ⟨B,gb,hb⟩ := hy.pair
  exact paired_of_signed A B ga gb ha hb

lemma signed_combined (σ : ℝ) (x : Coeff FinIndex) (z : Coeff TailIndex) :
    Signed σ (combined σ (Interpolation.join x z)) :=
  ⟨combined_smooth (join_norm x z) σ 2,_,Generated.synthesis (join_norm x z),
    combined_restore (join_norm x z)⟩

/-- A C² germ is sufficient at the interpolation nodes. The large-K
envelope has jumps between nodes. -/
def AtPositiveNodes (f : ℝ → ℝ) := ∀ n ∈ nodes, ContDiffAt ℝ 2 f n

lemma AtPositiveNodes.add (hx : AtPositiveNodes X) (hy : ContDiff ℝ 2 Y) :
    AtPositiveNodes (X+Y) := fun n hn => (hx n hn).add hy.contDiffAt

lemma AtPositiveNodes.diff (hx : AtPositiveNodes X) {n : ℤ} (hn : n ∈ nodes) :
    DifferentiableAt ℝ X n := (hx n hn).differentiableAt (by norm_num)

lemma zero_jets_of_coordinates {n : ℤ} (hn : n ∈ nodes)
    (hx : DifferentiableAt ℝ X n) (hy : DifferentiableAt ℝ Y n)
    (h : ∀ b, coordinate Y n b = -coordinate X n b) :
    (X + Y) n = 0 ∧ deriv (X + Y) n = 0 := by
  have hq : 0 < nodeQ (n%36) :=
    (by norm_num : (0:ℝ) < 1/7).trans (nodeQ_lower hn.2)
  have hr : Real.exp (jetRate n * n) / nodeQ (n%36) ≠ 0 := by positivity
  have hv : Y n = -X n := mul_left_cancel₀ hr (by rw [mul_neg]; exact h false)
  have hd : deriv Y n + jetShift n * Y n = -(deriv X n + jetShift n * X n) :=
    mul_left_cancel₀ hr (by rw [mul_neg]; exact h true)
  rw [hv] at hd
  rw [deriv_add hx hy,Pi.add_apply,hv]
  constructor <;> linarith

/-- Finite-system solution for an arbitrary prescribed profile, including
the free terms. -/
def coefficients (I : FiniteInverse σ) (f : ℝ → ℝ) := I.V (-finiteRows f)

def wave (σ : ℝ) (x : Coeff FinIndex) :=
  combined σ (Interpolation.join x 0)

theorem wave_signed (σ : ℝ) (x : Coeff FinIndex) : Signed σ (wave σ x) :=
  signed_combined σ x 0

theorem wave_eq_sum (σ : ℝ) (x : Coeff FinIndex) (t : ℝ) :
    wave σ x t = ∑ i : FinIndex, column σ i.1 i.2 t * x i := by
  have he (F : Family) : synthesis (Interpolation.join x 0) F t =
      ∑ i : FinIndex, F (.inl i) t * x i := by
    have h₀ : HasSum (fun i : TailIndex => F (.inr i) t * (0 : Coeff TailIndex) i) 0 := by
      simp
    have h : HasSum (fun i => F i t * Interpolation.join x 0 i)
        ((∑ i : FinIndex, F (.inl i) t * x i) + 0) :=
      HasSum.sum (hasSum_fintype (fun i : FinIndex => F (.inl i) t * x i)) h₀
    rw [add_zero] at h
    exact h.tsum_eq
  rw [wave,combined,Pole.signed,he,he,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change direct i.1 i.2 t * x i + σ * (dual i.1 i.2 t * x i) =
    (direct i.1 i.2 t + σ * dual i.1 i.2 t) * x i
  ring

theorem wave_coordinate (I : FiniteInverse σ) (f : ℝ → ℝ)
    {n : ℤ} (hn : n ∈ finiteNodes) (b : Bool) :
    coordinate (wave σ (coefficients I f)) n b = -coordinate f n b := by
  have he := finite_action σ (coefficients I f) 0 (⟨n,hn⟩,b)
  rw [map_zero,add_zero,coefficients,I.right] at he
  exact (combined_coordinate (join_norm (coefficients I f) 0) σ n b).unique he

def approximation (I : FiniteInverse σ) (g b : ℝ → ℝ) :=
  b + wave σ (coefficients I (g+b))

def residual (I : FiniteInverse σ) (g b : ℝ → ℝ) := g + approximation I g b

variable {g b : ℝ → ℝ} (I : FiniteInverse σ)

lemma approximation_signed (hb : Signed σ b) : Signed σ (approximation I g b) :=
  hb.add (wave_signed _ _)

lemma residual_nodes (hg : AtPositiveNodes g) (hb : Signed σ b) :
    AtPositiveNodes (residual I g b) :=
  hg.add (approximation_signed I hb).smooth

theorem residual_jets (hg : AtPositiveNodes g) (hb : Signed σ b)
    {n : ℤ} (hn : n ∈ finiteNodes) :
    residual I g b n = 0 ∧ deriv (residual I g b) n = 0 := by
  have h := ((mem_finiteNodes _).mp hn).1
  rw [residual,approximation,← add_assoc]
  exact zero_jets_of_coordinates h ((hg.add hb.smooth).diff h)
    ((wave_signed _ _).smooth.differentiable (by norm_num) _) (wave_coordinate I _ hn)

end Vortex.Repulsive
end
