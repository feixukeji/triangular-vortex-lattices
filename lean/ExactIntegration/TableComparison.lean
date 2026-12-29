import ExactIntegration.TableFirst
import ExactIntegration.TableBase

/-!
# A scalar test for rounding the square crossing

All finite shell values lie in checked rational intervals. The two
Gaussian factors and infinite tails are enclosed independently.
-/

noncomputable section
open SQ Real Set
namespace Vortex.SingleTable
open SquareBounds SquareBounds.Shape Mills

def difference (f : ℝ → ℝ) := sumG square f - sumG triangle f

theorem difference_range {f : ℝ → ℝ} {L H : ℝ} (hf : Bounded f)
    (p₁ p₂ p₄ p₅ p₈ p₉ p₁₀ p₁₃ t₁ t₃ t₄ t₇ t₉ t₁₂ t₁₃ : ℝ × ℝ)
    (s₁ : InRange (f 1) p₁) (s₂ : InRange (f 2) p₂) (s₄ : InRange (f 4) p₄)
    (s₅ : InRange (f 5) p₅) (s₈ : InRange (f 8) p₈) (s₉ : InRange (f 9) p₉)
    (s₁₀ : InRange (f 10) p₁₀) (s₁₃ : InRange (f 13) p₁₃)
    (h₁ : InRange (f d) t₁) (h₃ : InRange (f (d*3)) t₃)
    (h₄ : InRange (f (d*4)) t₄) (h₇ : InRange (f (d*7)) t₇) (h₉ : InRange (f (d*9)) t₉)
    (h₁₂ : InRange (f (d*12)) t₁₂) (h₁₃ : InRange (f (d*13)) t₁₃)
    (hl : L ≤ sqHead 0.043213918263772249 p₁.1 p₂.1 p₄.1 p₅.1 p₈.1 p₉.1 p₁₀.1 p₁₃.1 -
      triHead 0.026579933476419491 t₁.2 t₃.2 t₄.2 t₇.2 t₉.2 t₁₂.2 t₁₃.2 - 0.000000000000003)
    (hu : sqHead 0.043213918263772251 p₁.2 p₂.2 p₄.2 p₅.2 p₈.2 p₉.2 p₁₀.2 p₁₃.2 -
      triHead 0.026579933476419489 t₁.1 t₃.1 t₄.1 t₇.1 t₉.1 t₁₂.1 t₁₃.1 +
        0.000000000000003 ≤ H) : difference f ∈ Icc L H := by
  have hs := sq_bounds hf s₁ s₂ s₄ s₅ s₈ s₉ s₁₀ s₁₃
  have ht := tri_bounds hf h₁ h₃ h₄ h₇ h₉ h₁₂ h₁₃
  unfold difference
  constructor
  · linarith only [hl,hs.1,ht.2]
  · linarith only [hu,hs.2,ht.1]

set_option maxHeartbeats 1500000 in
theorem delta_tight : Δθ 1 ∈ Icc 0.0207453320521648 0.0207453320521709 := by
  have hh : InRange (1:ℝ) (1,1) := ⟨zero_le_one,le_rfl,le_rfl⟩
  have hf : Bounded (fun _ => 1) := fun _ hx => ⟨zero_le_one,le_add_of_nonneg_right hx⟩
  have he : Δθ 1 = difference (fun _ => 1) := by simp [Δθ,Δ,difference,sumG,cell]
  rw [he]
  apply difference_range hf (1,1) (1,1) (1,1) (1,1) (1,1) (1,1) (1,1) (1,1)
    (1,1) (1,1) (1,1) (1,1) (1,1) (1,1) (1,1)
    hh hh hh hh hh hh hh hh hh hh hh hh hh hh hh <;> norm_num [sqHead,triHead]

def factor (a : ℝ) := if a = 0 then 1 else √π*a

def probe (a x : ℝ) := factor a * F a (√x)

theorem probe_positive {a : ℝ} (ha : 0 < a) (x : ℝ) :
    probe a x = response (a*√x) := by
  rw [probe,factor,ite_eq_right ha.ne',F,response]
  ring

theorem probe_zero (x : ℝ) : probe 0 x = √x := by simp [probe,factor]

theorem probe_bounded {a : ℝ} (ha : 0 ≤ a) : Bounded (probe a) := by
  intro x hx
  rcases ha.eq_or_lt with h | h
  · rw [← h,probe_zero]
    exact ⟨sqrt_nonneg _,by nlinarith [sq_sqrt hx,sq_nonneg (√x-1)]⟩
  rw [probe,factor,ite_eq_right h.ne']
  refine ⟨mul_nonneg (by positivity) (F_nonneg (sqrt_nonneg _)),?_⟩
  have hh := F_lt_inv h (sqrt_nonneg x)
  rw [lt_div_iff₀ (by positivity),mul_comm] at hh
  exact hh.le.trans (le_add_of_nonneg_right hx)

theorem delta_probe {a : ℝ} (ha : 0 ≤ a) :
    b₂ a * difference (probe a) = factor a * Δθ 1 := by
  have he (B : Shape) : sumG B (probe a) = factor a * theta (cell B) (FG a) := by
    unfold sumG theta FG probe
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    ring
  rw [difference,he,he,← mul_sub,mul_left_comm,cell,cell,b₂]
  exact congrArg (factor a * ·) (div_mul_cancel₀ _ (Δ_FG_pos ha).ne')

theorem second_criterion {a b : ℝ} (L H : ℝ) (ha : 0 ≤ a) (hL : 0 < L)
    (h : difference (probe a) ∈ Icc L H)
    (hl : b - 0.0000000005 > 0)
    (h₁ : (b-0.0000000005) * H <
       (if a = 0 then 1 else 1.77245385090551602729*a) * 0.0207453320521648)
    (h₂ : (if a = 0 then 1 else 1.77245385090551602731*a) * 0.0207453320521709 <
       (b+0.0000000005) * L) : Rounded (b₂ a) b := by
  have hp : 0 < factor a := by
    unfold factor
    split
    · exact one_pos
    · rename_i hne
      exact mul_pos (by positivity) (lt_of_le_of_ne ha (Ne.symm hne))
  have hf : (if a = 0 then 1 else 1.77245385090551602729*a) ≤ factor a ∧
      factor a ≤ (if a = 0 then 1 else 1.77245385090551602731*a) := by
    unfold factor
    split
    · exact ⟨le_rfl,le_rfl⟩
    · exact ⟨mul_le_mul_of_nonneg_right sqrt_pi_tight.1.le ha,
        mul_le_mul_of_nonneg_right sqrt_pi_tight.2.le ha⟩
  have hd := delta_tight
  have hn := hL.trans_le h.1
  constructor
  · apply lt_of_mul_lt_mul_right _ hn.le
    rw [delta_probe ha]
    exact ((mul_le_mul_of_nonneg_left h.2 hl.le).trans_lt h₁).trans_le
      (mul_le_mul hf.1 hd.1 (by norm_num) hp.le)
  · apply lt_of_mul_lt_mul_right _ hn.le
    rw [delta_probe ha]
    exact ((mul_le_mul hf.2 hd.2 (Δθ_pos le_rfl).le (hp.le.trans hf.2)).trans_lt h₂).trans_le
      (mul_le_mul_of_nonneg_left h.1 (by linarith))

theorem single (x : ℝ) (hx : 0 ≤ x) : InRange x (x,x) := ⟨hx,le_rfl,le_rfl⟩

theorem first_tri : InRange d (1.154700538379251529,1.154700538379251530) :=
  ⟨by norm_num,d_tight.1,d_tight.2⟩

theorem tri_index (x : ℝ) (hx : 0 ≤ x) :
    InRange (d*x) (1.154700538379251529*x,1.154700538379251530*x) :=
  ⟨by dsimp; positivity,mul_le_mul_of_nonneg_right d_tight.1 hx,
    mul_le_mul_of_nonneg_right d_tight.2 hx⟩

theorem loose {a x : ℝ} {p : ℝ × ℝ} (ha : 0 ≤ a) (hx : InRange x p) (hp : p.2 ≤ 16) :
    InRange (probe a x) (0,17) := by
  obtain ⟨hl,hu⟩ := probe_bounded ha x hx.self_nonneg
  exact ⟨le_rfl,hl,hu.trans (by dsimp; linarith [hx.upper])⟩

theorem atZero {x L H : ℝ} {p : ℝ × ℝ} (hx : InRange x p) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hl : L^2 ≤ p.1) (hh : p.2 ≤ H^2) : InRange (probe 0 x) (L,H) := by
  rw [probe_zero]
  exact ⟨hL,(Real.le_sqrt hL hx.self_nonneg).mpr (hl.trans hx.lower),
    Real.sqrt_le_iff.mpr ⟨hH,hx.upper.trans hh⟩⟩

theorem byFraction {a x L H : ℝ} {p : ℝ × ℝ} (n : ℕ) (hx : InRange x p) (ha : 0 < a)
    (hp : 0 < p.1) (hp' : 0 < p.2)
    (hL : 0 ≤ L) (hl : L ≤ low (a^2*p.1) n) (hh : high (a^2*p.2) n ≤ H) :
    InRange (probe a x) (L,H) := by
  have he : (a * √x)^2 = a^2*x := by rw [mul_pow,sq_sqrt hx.self_nonneg]
  rw [probe_positive ha]
  have ht := mul_nonneg ha.le (sqrt_nonneg x)
  exact ⟨hL,hl.trans (lower_of_le_sq ht (by positivity)
    ((mul_le_mul_of_nonneg_left hx.lower (sq_nonneg a)).trans_eq he.symm) n),
    (upper_of_sq_le ht (by positivity)
      (he.trans_le (mul_le_mul_of_nonneg_left hx.upper (sq_nonneg _))) n).trans hh⟩

theorem byTaylor {a x L H : ℝ} {p : ℝ × ℝ} (l h : ℝ) (hx : InRange x p)
    (ha : 0 < a) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (h₁ : l^2 ≤ a^2*p.1) (h₂ : a^2*p.2 ≤ h^2)
    (hL : 0 ≤ L) (hr : ResponseRange l h L H) : InRange (probe a x) (L,H) := by
  have he : (a * √x)^2 = a^2*x := by rw [mul_pow,sq_sqrt hx.self_nonneg]
  have ht : a * √x ∈ Icc l h := by
    rw [mem_Icc,← sq_le_sq₀ hl (by positivity),← sq_le_sq₀ (by positivity) hh,he]
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hx.lower (sq_nonneg _)),
      (mul_le_mul_of_nonneg_left hx.upper (sq_nonneg _)).trans h₂⟩
  rw [probe_positive ha]
  exact ⟨hL,(hr.mem hl ht).1,(hr.mem hl ht).2⟩

end Vortex.SingleTable
