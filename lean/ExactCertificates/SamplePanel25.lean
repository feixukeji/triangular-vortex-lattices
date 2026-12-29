import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 25. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1400 : ℤ × ℤ := contributions% 1400 4
private theorem step1400_valid : Valid 1400 4 step1400 := by decide +kernel
private def step1404 : ℤ × ℤ := contributions% 1404 4
private theorem step1404_valid : Valid 1404 4 step1404 := by decide +kernel
private def step1408 : ℤ × ℤ := contributions% 1408 4
private theorem step1408_valid : Valid 1408 4 step1408 := by decide +kernel
private def step1412 : ℤ × ℤ := contributions% 1412 4
private theorem step1412_valid : Valid 1412 4 step1412 := by decide +kernel
private def step1416 : ℤ × ℤ := contributions% 1416 4
private theorem step1416_valid : Valid 1416 4 step1416 := by decide +kernel
private def step1420 : ℤ × ℤ := contributions% 1420 4
private theorem step1420_valid : Valid 1420 4 step1420 := by decide +kernel
private def step1424 : ℤ × ℤ := contributions% 1424 4
private theorem step1424_valid : Valid 1424 4 step1424 := by decide +kernel
private def step1428 : ℤ × ℤ := contributions% 1428 4
private theorem step1428_valid : Valid 1428 4 step1428 := by decide +kernel
private def step1432 : ℤ × ℤ := contributions% 1432 4
private theorem step1432_valid : Valid 1432 4 step1432 := by decide +kernel
private def step1436 : ℤ × ℤ := contributions% 1436 4
private theorem step1436_valid : Valid 1436 4 step1436 := by decide +kernel
private def step1440 : ℤ × ℤ := contributions% 1440 4
private theorem step1440_valid : Valid 1440 4 step1440 := by decide +kernel
private def step1444 : ℤ × ℤ := contributions% 1444 4
private theorem step1444_valid : Valid 1444 4 step1444 := by decide +kernel
private def step1448 : ℤ × ℤ := contributions% 1448 4
private theorem step1448_valid : Valid 1448 4 step1448 := by decide +kernel
private def step1452 : ℤ × ℤ := contributions% 1452 4
private theorem step1452_valid : Valid 1452 4 step1452 := by decide +kernel
def pair25 : ℤ × ℤ := step1400 + step1404 + step1408 + step1412 + step1416 + step1420 + step1424 + step1428 + step1432 + step1436 + step1440 + step1444 + step1448 + step1452
theorem panel25 : Valid 1400 56 pair25 :=
  (((((((((((((step1400_valid.join step1404_valid).join step1408_valid).join step1412_valid).join step1416_valid).join step1420_valid).join step1424_valid).join step1428_valid).join step1432_valid).join step1436_valid).join step1440_valid).join step1444_valid).join step1448_valid).join step1452_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
