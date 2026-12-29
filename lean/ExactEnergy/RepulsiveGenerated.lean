import ExactCertificates.ShellLift

/-!
# Radial pairs used in the two Fourier certificates

The free columns are Gaussian spectra. Every finite and infinite solve
contributes an absolutely summable synthesis. Keeping these two sources
explicit lets one prove Schwartz regularity independently of the
quadrature and positivity checks.
-/

namespace Vortex.Repulsive

open SQ MeasureTheory TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation

/-- Radial Fourier pairs built from spectra and interpolation series. -/
inductive Generated : RadialPair → Prop where
  | synthesis {a : Index → ℝ} {K : ℝ} (ha : HasSum (fun i => |a i|) K) :
      Generated (synthesisPair ha)
  | spectrum {α : Type} [MeasurableSpace α] {μ : Measure α} [SFinite μ] (F : Spectrum μ) :
      Generated F.radialPair
  | swap {R : RadialPair} (h : Generated R) : Generated R.swap
  | linear {P Q : RadialPair} (h : Generated P) (k : Generated Q) (c : ℝ) :
      Generated (linPair P Q c)

end Vortex.Repulsive
