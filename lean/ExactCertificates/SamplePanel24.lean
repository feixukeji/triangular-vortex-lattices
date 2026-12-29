import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 24. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1344 : ℤ × ℤ := contributions% 1344 4
private theorem step1344_valid : Valid 1344 4 step1344 := by decide +kernel
private def step1348 : ℤ × ℤ := contributions% 1348 4
private theorem step1348_valid : Valid 1348 4 step1348 := by decide +kernel
private def step1352 : ℤ × ℤ := contributions% 1352 4
private theorem step1352_valid : Valid 1352 4 step1352 := by decide +kernel
private def step1356 : ℤ × ℤ := contributions% 1356 4
private theorem step1356_valid : Valid 1356 4 step1356 := by decide +kernel
private def step1360 : ℤ × ℤ := contributions% 1360 4
private theorem step1360_valid : Valid 1360 4 step1360 := by decide +kernel
private def step1364 : ℤ × ℤ := contributions% 1364 4
private theorem step1364_valid : Valid 1364 4 step1364 := by decide +kernel
private def step1368 : ℤ × ℤ := contributions% 1368 4
private theorem step1368_valid : Valid 1368 4 step1368 := by decide +kernel
private def step1372 : ℤ × ℤ := contributions% 1372 4
private theorem step1372_valid : Valid 1372 4 step1372 := by decide +kernel
private def step1376 : ℤ × ℤ := contributions% 1376 4
private theorem step1376_valid : Valid 1376 4 step1376 := by decide +kernel
private def step1380 : ℤ × ℤ := contributions% 1380 4
private theorem step1380_valid : Valid 1380 4 step1380 := by decide +kernel
private def step1384 : ℤ × ℤ := contributions% 1384 4
private theorem step1384_valid : Valid 1384 4 step1384 := by decide +kernel
private def step1388 : ℤ × ℤ := contributions% 1388 4
private theorem step1388_valid : Valid 1388 4 step1388 := by decide +kernel
private def step1392 : ℤ × ℤ := contributions% 1392 4
private theorem step1392_valid : Valid 1392 4 step1392 := by decide +kernel
private def step1396 : ℤ × ℤ := contributions% 1396 4
private theorem step1396_valid : Valid 1396 4 step1396 := by decide +kernel
def pair24 : ℤ × ℤ := step1344 + step1348 + step1352 + step1356 + step1360 + step1364 + step1368 + step1372 + step1376 + step1380 + step1384 + step1388 + step1392 + step1396
theorem panel24 : Valid 1344 56 pair24 :=
  (((((((((((((step1344_valid.join step1348_valid).join step1352_valid).join step1356_valid).join step1360_valid).join step1364_valid).join step1368_valid).join step1372_valid).join step1376_valid).join step1380_valid).join step1384_valid).join step1388_valid).join step1392_valid).join step1396_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
