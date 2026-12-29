import Vortex.Measures
import Vortex.GapRigidity

/-! # Spectral equality conditions at full intercomponent coupling -/

open SQ SQ.Torus TriangularVortexLattices TriangularVortexLattices.ExactCertificates

namespace Vortex

variable {T : Torus} {K : ℕ}

/-- Distinct components with the same magnetic boundary phases are orthogonal. -/
def SameOrthogonal (U : Fin K → State T) : Prop :=
  ∀ i j, i ≠ j → (U i).phase.χ = (U j).phase.χ → overlap (U i) (U j) = 0

/-- Nonzero total-density modes lie on triangular shells after dilation. -/
def DirectShells (U : Fin K → State T) : Prop :=
  ∀ k : Label, k ≠ 0 → totalAmp U k ≠ 0 →
    ∃ n ∈ shells, beta * (sk T k / (K : ℝ)) = (n : ℝ)

/-- The dual shell condition uses the shifted coset for each ordered pair. -/
def MixedShells (U : Fin K → State T) : Prop :=
  ∀ i j k, mixedFreq (U i) (U j) k ≠ 0 → mixedAmp (U i) (U j) k ≠ 0 →
    ∃ n ∈ shells, beta * ((K : ℝ) * ‖mixedFreq (U i) (U j) k‖^2) = (n : ℝ)

end Vortex
