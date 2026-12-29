import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 27. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1512 : ℤ × ℤ := contributions% 1512 4
private theorem step1512_valid : Valid 1512 4 step1512 := by decide +kernel
private def step1516 : ℤ × ℤ := contributions% 1516 4
private theorem step1516_valid : Valid 1516 4 step1516 := by decide +kernel
private def step1520 : ℤ × ℤ := contributions% 1520 4
private theorem step1520_valid : Valid 1520 4 step1520 := by decide +kernel
private def step1524 : ℤ × ℤ := contributions% 1524 4
private theorem step1524_valid : Valid 1524 4 step1524 := by decide +kernel
private def step1528 : ℤ × ℤ := contributions% 1528 4
private theorem step1528_valid : Valid 1528 4 step1528 := by decide +kernel
private def step1532 : ℤ × ℤ := contributions% 1532 4
private theorem step1532_valid : Valid 1532 4 step1532 := by decide +kernel
private def step1536 : ℤ × ℤ := contributions% 1536 4
private theorem step1536_valid : Valid 1536 4 step1536 := by decide +kernel
private def step1540 : ℤ × ℤ := contributions% 1540 4
private theorem step1540_valid : Valid 1540 4 step1540 := by decide +kernel
private def step1544 : ℤ × ℤ := contributions% 1544 4
private theorem step1544_valid : Valid 1544 4 step1544 := by decide +kernel
private def step1548 : ℤ × ℤ := contributions% 1548 4
private theorem step1548_valid : Valid 1548 4 step1548 := by decide +kernel
private def step1552 : ℤ × ℤ := contributions% 1552 4
private theorem step1552_valid : Valid 1552 4 step1552 := by decide +kernel
private def step1556 : ℤ × ℤ := contributions% 1556 4
private theorem step1556_valid : Valid 1556 4 step1556 := by decide +kernel
private def step1560 : ℤ × ℤ := contributions% 1560 4
private theorem step1560_valid : Valid 1560 4 step1560 := by decide +kernel
private def step1564 : ℤ × ℤ := contributions% 1564 4
private theorem step1564_valid : Valid 1564 4 step1564 := by decide +kernel
def pair27 : ℤ × ℤ := step1512 + step1516 + step1520 + step1524 + step1528 + step1532 + step1536 + step1540 + step1544 + step1548 + step1552 + step1556 + step1560 + step1564
theorem panel27 : Valid 1512 56 pair27 :=
  (((((((((((((step1512_valid.join step1516_valid).join step1520_valid).join step1524_valid).join step1528_valid).join step1532_valid).join step1536_valid).join step1540_valid).join step1544_valid).join step1548_valid).join step1552_valid).join step1556_valid).join step1560_valid).join step1564_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
