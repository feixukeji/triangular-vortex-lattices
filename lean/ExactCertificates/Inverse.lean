import ExactCertificates.Blocks

/-!
# The inverse bound for the complete signed interpolation system

The only matrix input is a two-sided inverse of the actual finite
block M with norm at most 20. All other operator bounds are proved
for the infinite system. The common upper bound applies to either sign.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
namespace Interpolation

open Pole Vortex.Schur

abbrev Index := FinIndex ⊕ TailIndex

def node : Index → ℤ := Sum.elim (fun i => i.1.val) (fun i => i.1.val)
def kind : Index → Bool := Sum.elim Prod.snd Prod.snd

def join (x : Coeff FinIndex) (z : Coeff TailIndex) : Index → ℝ := Sum.elim x z

theorem join_norm (x : Coeff FinIndex) (z : Coeff TailIndex) :
    HasSum (fun i => |join x z i|) (‖x‖ + ‖z‖) :=
  HasSum.sum (coeff_norm x) (coeff_norm z)

def fullColumn (σ : ℝ) (j : Index) := column σ (node j) (kind j)

theorem finite_action (σ : ℝ) (x : Coeff FinIndex) (z : Coeff TailIndex) (i : FinIndex) :
    HasSum (fun j => coordinate (fullColumn σ j) i.1 i.2 * join x z j)
      ((M σ x + B σ z) i) :=
  HasSum.sum (M_action σ x i) (B_action σ z i)

theorem tail_action {σ : ℝ} (hσ : |σ| = 1) (x : Coeff FinIndex) (z : Coeff TailIndex)
    (i : TailIndex) :
    HasSum (fun j => coordinate (fullColumn σ j) i.1 i.2 * join x z j)
      ((C σ hσ x + (z + E σ z)) i) :=
  HasSum.sum (C_action hσ x i) (E_action σ z i)

structure FiniteInverse (σ : ℝ) where
  V : Coeff FinIndex →L[ℝ] Coeff FinIndex
  bound : ‖V‖ ≤ 20
  right : ∀ x, M σ (V x) = x
  left : ∀ x, V (M σ x) = x

variable {σ : ℝ} (hσ : |σ| = 1) (I : FiniteInverse σ)

theorem eta_bound :
    ‖E σ‖ + ‖C σ hσ‖ * ‖I.V‖ * ‖B σ‖ ≤ 1/10^12 := by
  have h := add_le_add (E_norm hσ) (mul_le_mul
    (mul_le_mul (C_norm hσ) I.bound (norm_nonneg _) (by norm_num))
    (B_norm hσ) (norm_nonneg _) (by norm_num))
  exact h.trans (by norm_num)

theorem inverse_bound :
    inverseBound ‖I.V‖ ‖B σ‖ ‖C σ hσ‖ (1/10^12) ≤ 1380000 := by
  unfold inverseBound
  have h₁ := add_le_add (le_refl (1:ℝ)) (mul_le_mul I.bound (B_norm hσ)
    (norm_nonneg _) (by norm_num))
  have h₂ := add_le_add (le_refl (1:ℝ)) (mul_le_mul (C_norm hσ) I.bound
    (norm_nonneg _) (by norm_num))
  exact (add_le_add I.bound (div_le_div_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (by norm_num)) (by norm_num :
      (0:ℝ) ≤ 1-1/10^12))).trans (by norm_num)

include I in
theorem solve (f : Coeff FinIndex) (t : Coeff TailIndex) :
    ∃ x z, M σ x + B σ z = f ∧ C σ hσ x + (z + E σ z) = t ∧
      ‖x‖ + ‖z‖ ≤ 1380000 * (‖f‖ + ‖t‖) ∧
      ∀ y w, M σ y + B σ w = f → C σ hσ y + (w + E σ w) = t → y = x ∧ w = z := by
  obtain ⟨x,z,hf,ht,hn,hu⟩ := Vortex.Schur.solve (M σ) I.V (B σ) (C σ hσ) (E σ)
    I.right I.left (eta_bound hσ I) (by norm_num) f t
  exact ⟨x,z,hf,ht,hn.trans (mul_le_mul_of_nonneg_right (inverse_bound hσ I) (by positivity)),hu⟩

theorem tail_correction (t : Coeff TailIndex) :
    ∃ x z, M σ x + B σ z = 0 ∧ C σ hσ x + (z + E σ z) = t ∧
      ‖z‖ ≤ ‖t‖ / (1 - 1/10^12) ∧ x = -I.V (B σ z) ∧ ‖x‖ ≤ 1360000 * ‖z‖ := by
  obtain ⟨x,z,hf,ht,hn,hx,hu⟩ := Vortex.Schur.correction (M σ) I.V (B σ) (C σ hσ) (E σ)
    I.right (eta_bound hσ I) (by norm_num) t
  have h₁ := mul_le_mul I.bound (B_norm hσ) (norm_nonneg _) (by norm_num)
  exact ⟨x,z,hf,ht,hn,hx,hu.trans (mul_le_mul_of_nonneg_right
    (h₁.trans (by norm_num)) (norm_nonneg _))⟩

end Interpolation
end
end TriangularVortexLattices.ExactCertificates
