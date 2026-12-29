import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 28. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1568 : ℤ × ℤ := contributions% 1568 4
private theorem step1568_valid : Valid 1568 4 step1568 := by decide +kernel
private def step1572 : ℤ × ℤ := contributions% 1572 4
private theorem step1572_valid : Valid 1572 4 step1572 := by decide +kernel
private def step1576 : ℤ × ℤ := contributions% 1576 4
private theorem step1576_valid : Valid 1576 4 step1576 := by decide +kernel
private def step1580 : ℤ × ℤ := contributions% 1580 4
private theorem step1580_valid : Valid 1580 4 step1580 := by decide +kernel
private def step1584 : ℤ × ℤ := contributions% 1584 4
private theorem step1584_valid : Valid 1584 4 step1584 := by decide +kernel
private def step1588 : ℤ × ℤ := contributions% 1588 4
private theorem step1588_valid : Valid 1588 4 step1588 := by decide +kernel
private def step1592 : ℤ × ℤ := contributions% 1592 4
private theorem step1592_valid : Valid 1592 4 step1592 := by decide +kernel
private def step1596 : ℤ × ℤ := contributions% 1596 4
private theorem step1596_valid : Valid 1596 4 step1596 := by decide +kernel
private def step1600 : ℤ × ℤ := contributions% 1600 4
private theorem step1600_valid : Valid 1600 4 step1600 := by decide +kernel
private def step1604 : ℤ × ℤ := contributions% 1604 4
private theorem step1604_valid : Valid 1604 4 step1604 := by decide +kernel
private def step1608 : ℤ × ℤ := contributions% 1608 4
private theorem step1608_valid : Valid 1608 4 step1608 := by decide +kernel
private def step1612 : ℤ × ℤ := contributions% 1612 4
private theorem step1612_valid : Valid 1612 4 step1612 := by decide +kernel
private def step1616 : ℤ × ℤ := contributions% 1616 4
private theorem step1616_valid : Valid 1616 4 step1616 := by decide +kernel
private def step1620 : ℤ × ℤ := contributions% 1620 4
private theorem step1620_valid : Valid 1620 4 step1620 := by decide +kernel
def pair28 : ℤ × ℤ := step1568 + step1572 + step1576 + step1580 + step1584 + step1588 + step1592 + step1596 + step1600 + step1604 + step1608 + step1612 + step1616 + step1620
theorem panel28 : Valid 1568 56 pair28 :=
  (((((((((((((step1568_valid.join step1572_valid).join step1576_valid).join step1580_valid).join step1584_valid).join step1588_valid).join step1592_valid).join step1596_valid).join step1600_valid).join step1604_valid).join step1608_valid).join step1612_valid).join step1616_valid).join step1620_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
