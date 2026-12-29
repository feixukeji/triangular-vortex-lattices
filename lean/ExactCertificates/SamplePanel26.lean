import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 26. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1456 : ℤ × ℤ := contributions% 1456 4
private theorem step1456_valid : Valid 1456 4 step1456 := by decide +kernel
private def step1460 : ℤ × ℤ := contributions% 1460 4
private theorem step1460_valid : Valid 1460 4 step1460 := by decide +kernel
private def step1464 : ℤ × ℤ := contributions% 1464 4
private theorem step1464_valid : Valid 1464 4 step1464 := by decide +kernel
private def step1468 : ℤ × ℤ := contributions% 1468 4
private theorem step1468_valid : Valid 1468 4 step1468 := by decide +kernel
private def step1472 : ℤ × ℤ := contributions% 1472 4
private theorem step1472_valid : Valid 1472 4 step1472 := by decide +kernel
private def step1476 : ℤ × ℤ := contributions% 1476 4
private theorem step1476_valid : Valid 1476 4 step1476 := by decide +kernel
private def step1480 : ℤ × ℤ := contributions% 1480 4
private theorem step1480_valid : Valid 1480 4 step1480 := by decide +kernel
private def step1484 : ℤ × ℤ := contributions% 1484 4
private theorem step1484_valid : Valid 1484 4 step1484 := by decide +kernel
private def step1488 : ℤ × ℤ := contributions% 1488 4
private theorem step1488_valid : Valid 1488 4 step1488 := by decide +kernel
private def step1492 : ℤ × ℤ := contributions% 1492 4
private theorem step1492_valid : Valid 1492 4 step1492 := by decide +kernel
private def step1496 : ℤ × ℤ := contributions% 1496 4
private theorem step1496_valid : Valid 1496 4 step1496 := by decide +kernel
private def step1500 : ℤ × ℤ := contributions% 1500 4
private theorem step1500_valid : Valid 1500 4 step1500 := by decide +kernel
private def step1504 : ℤ × ℤ := contributions% 1504 4
private theorem step1504_valid : Valid 1504 4 step1504 := by decide +kernel
private def step1508 : ℤ × ℤ := contributions% 1508 4
private theorem step1508_valid : Valid 1508 4 step1508 := by decide +kernel
def pair26 : ℤ × ℤ := step1456 + step1460 + step1464 + step1468 + step1472 + step1476 + step1480 + step1484 + step1488 + step1492 + step1496 + step1500 + step1504 + step1508
theorem panel26 : Valid 1456 56 pair26 :=
  (((((((((((((step1456_valid.join step1460_valid).join step1464_valid).join step1468_valid).join step1472_valid).join step1476_valid).join step1480_valid).join step1484_valid).join step1488_valid).join step1492_valid).join step1496_valid).join step1500_valid).join step1504_valid).join step1508_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
