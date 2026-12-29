import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 12. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step672 : ℤ × ℤ := contributions% 672 4
private theorem step672_valid : Valid 672 4 step672 := by decide +kernel
private def step676 : ℤ × ℤ := contributions% 676 4
private theorem step676_valid : Valid 676 4 step676 := by decide +kernel
private def step680 : ℤ × ℤ := contributions% 680 4
private theorem step680_valid : Valid 680 4 step680 := by decide +kernel
private def step684 : ℤ × ℤ := contributions% 684 4
private theorem step684_valid : Valid 684 4 step684 := by decide +kernel
private def step688 : ℤ × ℤ := contributions% 688 4
private theorem step688_valid : Valid 688 4 step688 := by decide +kernel
private def step692 : ℤ × ℤ := contributions% 692 4
private theorem step692_valid : Valid 692 4 step692 := by decide +kernel
private def step696 : ℤ × ℤ := contributions% 696 4
private theorem step696_valid : Valid 696 4 step696 := by decide +kernel
private def step700 : ℤ × ℤ := contributions% 700 4
private theorem step700_valid : Valid 700 4 step700 := by decide +kernel
private def step704 : ℤ × ℤ := contributions% 704 4
private theorem step704_valid : Valid 704 4 step704 := by decide +kernel
private def step708 : ℤ × ℤ := contributions% 708 4
private theorem step708_valid : Valid 708 4 step708 := by decide +kernel
private def step712 : ℤ × ℤ := contributions% 712 4
private theorem step712_valid : Valid 712 4 step712 := by decide +kernel
private def step716 : ℤ × ℤ := contributions% 716 4
private theorem step716_valid : Valid 716 4 step716 := by decide +kernel
private def step720 : ℤ × ℤ := contributions% 720 4
private theorem step720_valid : Valid 720 4 step720 := by decide +kernel
private def step724 : ℤ × ℤ := contributions% 724 4
private theorem step724_valid : Valid 724 4 step724 := by decide +kernel
def pair12 : ℤ × ℤ := step672 + step676 + step680 + step684 + step688 + step692 + step696 + step700 + step704 + step708 + step712 + step716 + step720 + step724
theorem panel12 : Valid 672 56 pair12 :=
  (((((((((((((step672_valid.join step676_valid).join step680_valid).join step684_valid).join step688_valid).join step692_valid).join step696_valid).join step700_valid).join step704_valid).join step708_valid).join step712_valid).join step716_valid).join step720_valid).join step724_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
