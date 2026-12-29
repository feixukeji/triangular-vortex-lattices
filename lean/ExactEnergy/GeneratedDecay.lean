import ExactEnergy.RepulsiveGenerated
import ExactFourier.GaussianSchwartz

/-! # Schwartz regularity of the actual interpolating Fourier pairs -/

noncomputable section
open SQ MeasureTheory TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real FourierTransform SchwartzMap

namespace Vortex.Repulsive

private def Decays (f : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ s, 0 ≤ s → |f s| ≤ C * Real.exp (-c*s)

private lemma weaker {c d C D s : ℝ} (hs : 0 ≤ s) (hc : d ≤ c) (hC : 0 ≤ C) (hD : C ≤ D) :
    C * Real.exp (-c*s) ≤ D * Real.exp (-d*s) :=
  mul_le_mul hD (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hs))
    (Real.exp_pos _).le (hC.trans hD)

private lemma Decays.linear {f g : ℝ → ℝ} (hf : Decays f) (hg : Decays g) (a : ℝ) :
    Decays (fun t => f t + g t * a) := by
  obtain ⟨c,C,hc,hC,hf⟩ := hf
  obtain ⟨d,D,hd,hD,hg⟩ := hg
  refine ⟨min c d,C+D*|a|,lt_min hc hd,by positivity,fun s hs => ?_⟩
  apply (abs_add_le _ _).trans
  rw [abs_mul,add_mul,mul_right_comm D]
  exact add_le_add ((hf _ hs).trans (weaker hs (min_le_left _ _) hC le_rfl))
    (mul_le_mul_of_nonneg_right ((hg _ hs).trans (weaker hs (min_le_right _ _) hD le_rfl))
      (abs_nonneg _))

private lemma synthesis_decays {a : Index → ℝ} {K : ℝ}
    (ha : HasSum (fun i => |a i|) K) {F : Family} (hf : ∀ i, Controlled (F i)) :
    Decays (restore (synthesis a F)) := by
  have hK : 0 ≤ K := ha.nonneg (fun _ => abs_nonneg _)
  have hβ := beta_pos
  refine ⟨π * (17/50*beta),408*K,by positivity,by positivity,fun s hs => ?_⟩
  rw [restore_vortex,Vortex.G,abs_mul,abs_of_pos (Real.exp_pos _),neg_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (synthesis_positive ha hf (mul_nonneg hβ.le hs))
    (Real.exp_pos _).le

private lemma spectrum_decays {α : Type} [MeasurableSpace α] {μ : Measure α} (F : Spectrum μ) :
    Decays (fun s => (F.profile s).re) :=
  ⟨π*F.lower,F.mass,mul_pos Real.pi_pos F.lower_pos,F.mass_nonneg,
    fun _ hs => (Complex.abs_re_le_norm _).trans (F.profile_norm hs)⟩

private theorem decay {R : RadialPair} (h : Generated R) : Decays R.f ∧ Decays R.g := by
  induction h with
  | synthesis ha => exact ⟨synthesis_decays ha D_control,synthesis_decays ha G_control⟩
  | spectrum F => exact ⟨spectrum_decays F,spectrum_decays F.dual⟩
  | swap _ ih => exact ih.symm
  | linear _ _ a ih ik => exact ⟨ih.1.linear ik.1 a,ih.2.linear ik.2 a⟩

def SchwartzRadial (R : RadialPair) : Prop :=
  ∃ g : 𝓢(Plane,ℂ), (g : Plane → ℂ) = fun x => (R.f (‖x‖^2) : ℂ)

theorem Generated.schwartz {R : RadialPair} (h : Generated R) : SchwartzRadial R := by
  obtain ⟨⟨c,C,hc,hC,hf⟩,⟨d,D,hd,hD,hg⟩⟩ := decay h
  refine schwartz_of_gaussian_pair R.continuous_plane_f (C := max C D) (lt_min hc hd) ?_ ?_
  · intro x
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (hf _ (sq_nonneg _)).trans (weaker (sq_nonneg _) (min_le_left _ _) hC (le_max_left _ _))
  · intro x
    rw [R.fourier,Complex.norm_real,Real.norm_eq_abs]
    exact (hg _ (sq_nonneg _)).trans (weaker (sq_nonneg _) (min_le_right _ _) hD (le_max_right _ _))

end Vortex.Repulsive
end
