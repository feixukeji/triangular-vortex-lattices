-- Adapted for this project from Xulei Sun, square-crystal-ground-states-main (Apache-2.0).
-- Extracted and ported to Lean and Mathlib 4.36.0. See THIRD_PARTY.md.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.InfiniteSum.Module
open Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace SQ

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The vector `k₀ B₀ + k₁ B₁` of the lattice with basis `B`. -/
noncomputable def latVec (B : Module.Basis (Fin 2) ℝ Plane) (k : Fin 2 → ℤ) : Plane :=
  (k 0 : ℝ) • B 0 + (k 1 : ℝ) • B 1

/-- Area of the fundamental cell of the lattice with basis `B`. -/
noncomputable def cellArea (B : Module.Basis (Fin 2) ℝ Plane) : ℝ :=
  |B 0 0 * B 1 1 - B 0 1 * B 1 0|

/-- The lattice vector `k₀ ω₀ + k₁ ω₁` in `ℂ`. -/
noncomputable def clat (ω : Module.Basis (Fin 2) ℝ ℂ) (k : Fin 2 → ℤ) : ℂ :=
  (k 0 : ℂ) * ω 0 + (k 1 : ℂ) * ω 1

/-- Area of the fundamental cell. -/
noncomputable def carea (ω : Module.Basis (Fin 2) ℝ ℂ) : ℝ := |(conj (ω 0) * ω 1).im|

/-- Lowest Landau level: `u(z) e^{π|z|²/2}` is entire. -/
def IsLLL (u : ℂ → ℂ) : Prop :=
  Differentiable ℂ (fun z => u z * (Real.exp (π * ‖z‖ ^ 2 / 2) : ℂ))

/-- Magnetic translation `(T_a u)(z) = e^{iπ a×z} u(z - a)`, `a×z = Im(ā z)`. -/
noncomputable def magTrans (a : ℂ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (π * Complex.I * ((conj a * z).im : ℂ)) * u (z - a)

/-- `u` is an eigenfunction, with eigenvalue of modulus one, of all magnetic translations by
lattice vectors (arbitrary boundary phases). -/
def QuasiPeriodic (ω : Module.Basis (Fin 2) ℝ ℂ) (u : ℂ → ℂ) : Prop :=
  ∀ k, ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ z, magTrans (clat ω k) u z = χ * u z

/-- Average over the fundamental cell. -/
noncomputable def cellAvg (ω : Module.Basis (Fin 2) ℝ ℂ) (F : ℂ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F ((s : ℂ) * ω 0 + (t : ℂ) * ω 1)

/-- Mass of a component. -/
noncomputable def mass (ω : Module.Basis (Fin 2) ℝ ℂ) (u : ℂ → ℂ) : ℝ :=
  cellAvg ω (fun z => ‖u z‖ ^ 2)

end SQ
