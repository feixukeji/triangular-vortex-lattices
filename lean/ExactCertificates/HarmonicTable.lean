import ExactCertificates.TaylorHarmonics
import ExactCertificates.Indexing
import ExactCertificates.SuffixCache

/-!
# Constant factors in the periodic columns

All twenty columns use the same factors for every derivative and center.
The elaborator proposes a table of integer triples. Kernel reduction checks
each triple against its trigonometric expression.
-/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
open SQC Pole Bounds

set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def poleOrder (a : ℕ) := Interpolation.order (listedSlope a)
def coefficientB (a : ℕ) (l : Fin 16) :=
  harmonicCoeffB (poleOrder a) (listedNode a) l

open Lean Elab Term in
local elab "coefficientTable%" : term => do
  let values := (List.range 20).map fun a =>
    (List.finRange 16).map fun l => fields (coefficientB a l)
  return toExpr values

def values : List (List (ℤ × ℤ × ℕ)) := coefficientTable%

def cache (a : ℕ) (l : Fin 16) : CB :=
  fromFields (((values[a]?.getD [])[l.val]?).getD default)

private theorem valid : ∀ a : Fin 20, ∀ l : Fin 16,
    fields (cache a.val l) = fields (coefficientB a.val l) := by
  decide +kernel

theorem cache_mem (a : Fin 20) (l : Fin 16) :
    (cache a.val l).Mem (harmonicCoeff (poleOrder a.val) (listedNode a.val) l) := by
  have h : cache a.val l = coefficientB a.val l := congrArg fromFields (valid a l)
  rw [h]
  exact harmonicCoeff_mem _ _ _

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
