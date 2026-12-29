import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 10. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step560 : ℤ × ℤ := contributions% 560 4
private theorem step560_valid : Valid 560 4 step560 := by decide +kernel
private def step564 : ℤ × ℤ := contributions% 564 4
private theorem step564_valid : Valid 564 4 step564 := by decide +kernel
private def step568 : ℤ × ℤ := contributions% 568 4
private theorem step568_valid : Valid 568 4 step568 := by decide +kernel
private def step572 : ℤ × ℤ := contributions% 572 4
private theorem step572_valid : Valid 572 4 step572 := by decide +kernel
private def step576 : ℤ × ℤ := contributions% 576 4
private theorem step576_valid : Valid 576 4 step576 := by decide +kernel
private def step580 : ℤ × ℤ := contributions% 580 4
private theorem step580_valid : Valid 580 4 step580 := by decide +kernel
private def step584 : ℤ × ℤ := contributions% 584 4
private theorem step584_valid : Valid 584 4 step584 := by decide +kernel
private def step588 : ℤ × ℤ := contributions% 588 4
private theorem step588_valid : Valid 588 4 step588 := by decide +kernel
private def step592 : ℤ × ℤ := contributions% 592 4
private theorem step592_valid : Valid 592 4 step592 := by decide +kernel
private def step596 : ℤ × ℤ := contributions% 596 4
private theorem step596_valid : Valid 596 4 step596 := by decide +kernel
private def step600 : ℤ × ℤ := contributions% 600 4
private theorem step600_valid : Valid 600 4 step600 := by decide +kernel
private def step604 : ℤ × ℤ := contributions% 604 4
private theorem step604_valid : Valid 604 4 step604 := by decide +kernel
private def step608 : ℤ × ℤ := contributions% 608 4
private theorem step608_valid : Valid 608 4 step608 := by decide +kernel
private def step612 : ℤ × ℤ := contributions% 612 4
private theorem step612_valid : Valid 612 4 step612 := by decide +kernel
def pair10 : ℤ × ℤ := step560 + step564 + step568 + step572 + step576 + step580 + step584 + step588 + step592 + step596 + step600 + step604 + step608 + step612
theorem panel10 : Valid 560 56 pair10 :=
  (((((((((((((step560_valid.join step564_valid).join step568_valid).join step572_valid).join step576_valid).join step580_valid).join step584_valid).join step588_valid).join step592_valid).join step596_valid).join step600_valid).join step604_valid).join step608_valid).join step612_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
