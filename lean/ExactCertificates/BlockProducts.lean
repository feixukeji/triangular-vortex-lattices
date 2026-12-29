module
public import ExactCertificates.BlockData
/-!
# Exact integer residuals of the two preconditioners

A kernel calculation for each group of four columns bounds the errors
of the products with both trial matrices in ℓ¹. The common scale is 10^20.
-/
@[expose] public section
namespace TriangularVortexLattices.ExactCertificates.BlockData
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

def goodColumn (j : ℕ) : Prop :=
  colError negRows negCols j ≤ 10^22 ∧ colError posRows posCols j ≤ 10^22

instance (j : ℕ) : Decidable (goodColumn j) := by unfold goodColumn; infer_instance

private theorem batch0 : ∀ j : Fin 4, goodColumn (0 + j.val) := by decide +kernel
private theorem batch1 : ∀ j : Fin 4, goodColumn (4 + j.val) := by decide +kernel
private theorem batch2 : ∀ j : Fin 4, goodColumn (8 + j.val) := by decide +kernel
private theorem batch3 : ∀ j : Fin 4, goodColumn (12 + j.val) := by decide +kernel
private theorem batch4 : ∀ j : Fin 4, goodColumn (16 + j.val) := by decide +kernel
private theorem batch5 : ∀ j : Fin 4, goodColumn (20 + j.val) := by decide +kernel
private theorem batch6 : ∀ j : Fin 4, goodColumn (24 + j.val) := by decide +kernel
private theorem batch7 : ∀ j : Fin 4, goodColumn (28 + j.val) := by decide +kernel
private theorem batch8 : ∀ j : Fin 4, goodColumn (32 + j.val) := by decide +kernel
private theorem batch9 : ∀ j : Fin 4, goodColumn (36 + j.val) := by decide +kernel
private theorem batch10 : ∀ j : Fin 4, goodColumn (40 + j.val) := by decide +kernel
private theorem batch11 : ∀ j : Fin 4, goodColumn (44 + j.val) := by decide +kernel
private theorem batch12 : ∀ j : Fin 4, goodColumn (48 + j.val) := by decide +kernel
private theorem batch13 : ∀ j : Fin 4, goodColumn (52 + j.val) := by decide +kernel
private theorem batch14 : ∀ j : Fin 4, goodColumn (56 + j.val) := by decide +kernel
private theorem batch15 : ∀ j : Fin 4, goodColumn (60 + j.val) := by decide +kernel
private theorem batch16 : ∀ j : Fin 4, goodColumn (64 + j.val) := by decide +kernel
private theorem batch17 : ∀ j : Fin 4, goodColumn (68 + j.val) := by decide +kernel
private theorem batch18 : ∀ j : Fin 2, goodColumn (72 + j.val) := by decide +kernel

theorem all_columns (j : Fin 74) : goodColumn j := by
  by_cases h0 : j.val < 4
  · have h := batch0 ⟨j.val - 0, by omega⟩
    rwa [show 0 + (⟨j.val - 0, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h1 : j.val < 8
  · have h := batch1 ⟨j.val - 4, by omega⟩
    rwa [show 4 + (⟨j.val - 4, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h2 : j.val < 12
  · have h := batch2 ⟨j.val - 8, by omega⟩
    rwa [show 8 + (⟨j.val - 8, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h3 : j.val < 16
  · have h := batch3 ⟨j.val - 12, by omega⟩
    rwa [show 12 + (⟨j.val - 12, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h4 : j.val < 20
  · have h := batch4 ⟨j.val - 16, by omega⟩
    rwa [show 16 + (⟨j.val - 16, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h5 : j.val < 24
  · have h := batch5 ⟨j.val - 20, by omega⟩
    rwa [show 20 + (⟨j.val - 20, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h6 : j.val < 28
  · have h := batch6 ⟨j.val - 24, by omega⟩
    rwa [show 24 + (⟨j.val - 24, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h7 : j.val < 32
  · have h := batch7 ⟨j.val - 28, by omega⟩
    rwa [show 28 + (⟨j.val - 28, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h8 : j.val < 36
  · have h := batch8 ⟨j.val - 32, by omega⟩
    rwa [show 32 + (⟨j.val - 32, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h9 : j.val < 40
  · have h := batch9 ⟨j.val - 36, by omega⟩
    rwa [show 36 + (⟨j.val - 36, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h10 : j.val < 44
  · have h := batch10 ⟨j.val - 40, by omega⟩
    rwa [show 40 + (⟨j.val - 40, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h11 : j.val < 48
  · have h := batch11 ⟨j.val - 44, by omega⟩
    rwa [show 44 + (⟨j.val - 44, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h12 : j.val < 52
  · have h := batch12 ⟨j.val - 48, by omega⟩
    rwa [show 48 + (⟨j.val - 48, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h13 : j.val < 56
  · have h := batch13 ⟨j.val - 52, by omega⟩
    rwa [show 52 + (⟨j.val - 52, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h14 : j.val < 60
  · have h := batch14 ⟨j.val - 56, by omega⟩
    rwa [show 56 + (⟨j.val - 56, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h15 : j.val < 64
  · have h := batch15 ⟨j.val - 60, by omega⟩
    rwa [show 60 + (⟨j.val - 60, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h16 : j.val < 68
  · have h := batch16 ⟨j.val - 64, by omega⟩
    rwa [show 64 + (⟨j.val - 64, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  by_cases h17 : j.val < 72
  · have h := batch17 ⟨j.val - 68, by omega⟩
    rwa [show 68 + (⟨j.val - 68, by omega⟩ : Fin 4).val = j.val by dsimp; omega] at h
  have h := batch18 ⟨j.val - 72, by omega⟩
  rwa [show 72 + (⟨j.val - 72, by omega⟩ : Fin 2).val = j.val by dsimp; omega] at h

end TriangularVortexLattices.ExactCertificates.BlockData
end
