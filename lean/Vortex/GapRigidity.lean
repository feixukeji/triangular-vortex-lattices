import Vortex.Weights
import ExactFourier.Rigidity

/-!
# The zero sets of both infinite spectral gaps

Vanishing of the enlarged-node gap and vanishing of the true-shell gap are
each equivalent to the simple triangular divisor, at every positive flux.
-/
noncomputable section
open SQ SQ.Torus TriangularVortexLattices TriangularVortexLattices.ExactCertificates
open scoped Real
namespace Vortex

variable {T : Torus}

lemma tri_mode (j : Label) :
    beta * ‖triTorus.lat j‖^2 = (triNorm (j 0) (j 1) : ℝ) := by
  rw [norm_tri_lat_sq, show beta = triBeta from rfl, mul_div_cancel₀ _ triBeta_pos.ne']
  unfold triNorm
  push_cast
  rfl

theorem triTorus_mode (j : Label) :
    beta * sk triTorus j = (triNorm (j 0) (j 1) : ℝ) := by
  rw [sk,ak,triTorus_N,Nat.cast_one,div_one]
  exact tri_mode j

theorem triangular_on_triTorus (u : State triTorus) : Triangular u :=
  triangular_of_shells u fun k _ => ⟨_,triTorus_mode k⟩

lemma mode_on_shell {x : ℝ} (hx : 0 < x) {i j : ℤ}
    (he : beta*x = (triNorm i j : ℝ)) : triNorm i j ∈ shells := by
  have h : 0 < (triNorm i j : ℝ) := he ▸ mul_pos beta_pos hx
  exact ⟨by exact_mod_cast h, i,j,rfl⟩

theorem Triangular.support_shells {u : State T} (hu : Triangular u) {k : Label}
    (hk : k ≠ 0) (hq : 0 < q u k) : ∃ n ∈ shells, beta * sk T k = (n : ℝ) := by
  obtain ⟨r,hr,_,hm⟩ := hu.modes
  have he : ∃ j, T.ak k = r * triTorus.lat j := by
    by_contra hn
    simp [hm k,hn] at hq
  obtain ⟨j,hj⟩ := he
  have h : beta * sk T k = (triNorm (j 0) (j 1) : ℝ) := by
    rw [sk,hj,norm_mul,hr,one_mul,tri_mode]
  exact ⟨_,mode_on_shell (sk_pos T hk) h,h⟩

theorem integerDist_zero_iff {X : Set ℤ} (hX : X.Nonempty) {t : ℝ} :
    integerDist X t = 0 ↔ ∃ n ∈ X, t = (n:ℝ) := by
  constructor
  · intro h
    obtain ⟨n,hn,he⟩ := integerDist_attained hX t
    exact ⟨n,hn,sub_eq_zero.mp (abs_eq_zero.mp (he.symm.trans h))⟩
  · rintro ⟨n,hn,rfl⟩
    exact Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hn)

lemma nodeWeight_eq_zero {x : ℝ} (hx : 0 < x) :
    nodeWeight x = 0 ↔ ∃ n ∈ nodes, beta*x = (n:ℝ) := by
  rw [nodeWeight,ite_eq_right hx.ne',mul_eq_zero,or_iff_right (G_pos _ _).ne',
    sq_eq_zero_iff, integerDist_zero_iff ⟨1,one_mem_nodes⟩]

lemma shellWeight_eq_zero {x : ℝ} (hx : 0 < x) :
    shellWeight x = 0 ↔ ∃ n ∈ shells, beta*x = (n:ℝ) := by
  have hβ := beta_pos
  rw [shellWeight,ite_eq_right hx.ne',stabilityWeight_eq,mul_eq_zero,
    or_iff_right (Real.exp_pos _).ne', mul_eq_zero, or_iff_right (by positivity),sq_eq_zero_iff,
    integerDist_zero_iff ⟨_,square_mem_shells (m := 1) one_pos⟩]

private theorem gap_zero_iff (u : State T) (P : ℝ → ℝ) (hp : P 0 = 0)
    (hn : ∀ x, 0 ≤ x → 0 ≤ P x) (hs : Summable fun k => P (sk T k))
    {X : Set ℤ} (hX : shells ⊆ X)
    (hz : ∀ x, 0 < x → (P x = 0 ↔ ∃ n ∈ X, beta*x = (n:ℝ))) :
    spectrum u P = 0 ↔ Triangular u := by
  constructor
  · intro he
    apply triangular_of_shells
    intro k hq
    by_cases hk : k = 0
    · exact ⟨0, by simp [hk]⟩
    have h := (summable_mul_q u hs).le_tsum k
      (fun l _ => mul_nonneg (hn _ (sk_nonneg T l)) (q_bounds u l).1)
    change P (sk T k) * q u k ≤ spectrum u P at h
    rw [he] at h
    have h₀ := le_antisymm (nonpos_of_mul_nonpos_left h hq) (hn _ (sk_nonneg T k))
    obtain ⟨n,_,he'⟩ := (hz _ (sk_pos T hk)).mp h₀
    exact ⟨n,he'⟩
  · intro hu
    unfold spectrum
    rw [← tsum_zero (β := Label) (α := ℝ)]
    apply tsum_congr
    intro k
    by_cases hk : k = 0
    · simp [hk,hp]
    rcases (q_bounds u k).1.eq_or_lt with hq|hq
    · rw [← hq,mul_zero]
    obtain ⟨n,hn',he⟩ := hu.support_shells hk hq
    rw [(hz _ (sk_pos T hk)).mpr ⟨n,hX hn',he⟩,zero_mul]

theorem nodeGap_zero_iff (u : State T) : nodeGap u = 0 ↔ Triangular u :=
  gap_zero_iff u nodeWeight nodeWeight_zero (fun x _ => nodeWeight_nonneg x)
    (summable_nodeWeight T) shells_subset_nodes (fun _ hx => nodeWeight_eq_zero hx)

theorem shellGap_zero_iff (u : State T) : shellGap u = 0 ↔ Triangular u :=
  gap_zero_iff u shellWeight shellWeight_zero (fun _ hx => shellWeight_nonneg hx)
    (summable_shellWeight T) (Set.Subset.refl shells) (fun _ hx => shellWeight_eq_zero hx)

theorem nodeGap_pos_iff (u : State T) : 0 < nodeGap u ↔ ¬Triangular u := by
  rw [← nodeGap_zero_iff]
  exact (nodeGap_nonneg u).lt_iff_ne'
theorem shellGap_pos_iff (u : State T) : 0 < shellGap u ↔ ¬Triangular u := by
  rw [← shellGap_zero_iff]
  exact (shellGap_nonneg u).lt_iff_ne'

end Vortex
