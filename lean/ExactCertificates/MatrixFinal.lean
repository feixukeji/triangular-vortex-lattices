import ExactCertificates.CoreRows
import ExactCertificates.SampleConclusion
import ExactCertificates.TailConclusion
import ExactCertificates.VanishingFinal

/-!
# The two analytic interpolation matrices

The periodic columns are evaluated directly. The other columns use full
quadrature for nodes below 25, truncated quadrature up to 60, and a
decay estimate for the remaining nodes. All entries include normalization.
-/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Interpolation BlockData

theorem matrix_enclosure (plus : Bool) (i j : FinIndex) :
    |entry (if plus then 1 else -1) i j - center (centralRows plus) i j| ≤ 1/10^15 := by
  by_cases hj : j.1.val ∈ coreNodes
  · exact (core_enclosure plus i j hj).trans (by norm_num)
  by_cases hi : i.1.val < 25
  · exact near_enclosure15 plus i j hi hj
  by_cases hk : i.1.val < 61
  · exact tail_enclosure15 plus i j (le_of_not_gt hi) hk hj
  exact vanishing_enclosure15 plus i j (le_of_not_gt hk) hj

theorem matrix_enclosure14 (plus : Bool) (i j : FinIndex) :
    |entry (if plus then 1 else -1) i j - center (centralRows plus) i j| ≤ 1/10^14 :=
  (matrix_enclosure plus i j).trans (by norm_num)

theorem signed_inverse (plus : Bool) : Nonempty (FiniteInverse (if plus then 1 else -1)) :=
  inverse_of_enclosure plus (fun i j => (matrix_enclosure plus i j).trans (by norm_num))

theorem negative_inverse : Nonempty (FiniteInverse (-1)) := signed_inverse false

theorem positive_inverse : Nonempty (FiniteInverse 1) := signed_inverse true

end TriangularVortexLattices.ExactCertificates.Bounds
