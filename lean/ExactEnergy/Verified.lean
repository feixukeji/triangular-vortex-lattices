import ExactCertificates.TaylorFinal
import ExactCertificates.HarmonicFinal
import ExactEnergy.RepulsiveSeeds
import ExactEnergy.RepulsiveAllRows
import ExactEnergy.RepulsiveCombine
import ExactEnergy.MatrixFinal

/-! # From kernel-checked integer identities to all parameter families -/

open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation

namespace Vortex.Repulsive
open Compact Rows

theorem certified_basis : Fast.basis.Valid :=
  Fast.basis_valid Harmonics.fastBoxes_eq (fun j _ hn i _ hk => Radial.seed_mem j hn i hk)

theorem certified_rows :
    ∃ (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1), FiniteTests Im Ip :=
  Packing.certificates Packing.seeds certified_basis close_minus close_plus Packing.rowTests
    (Fast.Packets.panelTests Fast.Packets.allSigns)

theorem verified :
    ∃ (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1), SingleChecks Im ∧ MultiChecks Im Ip := by
  obtain ⟨m,p,h⟩ := certified_rows
  exact ⟨m,p,h.single,h.multi⟩

end Vortex.Repulsive
