import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 23. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1288 : ℤ × ℤ := contributions% 1288 4
private theorem step1288_valid : Valid 1288 4 step1288 := by decide +kernel
private def step1292 : ℤ × ℤ := contributions% 1292 4
private theorem step1292_valid : Valid 1292 4 step1292 := by decide +kernel
private def step1296 : ℤ × ℤ := contributions% 1296 4
private theorem step1296_valid : Valid 1296 4 step1296 := by decide +kernel
private def step1300 : ℤ × ℤ := contributions% 1300 4
private theorem step1300_valid : Valid 1300 4 step1300 := by decide +kernel
private def step1304 : ℤ × ℤ := contributions% 1304 4
private theorem step1304_valid : Valid 1304 4 step1304 := by decide +kernel
private def step1308 : ℤ × ℤ := contributions% 1308 4
private theorem step1308_valid : Valid 1308 4 step1308 := by decide +kernel
private def step1312 : ℤ × ℤ := contributions% 1312 4
private theorem step1312_valid : Valid 1312 4 step1312 := by decide +kernel
private def step1316 : ℤ × ℤ := contributions% 1316 4
private theorem step1316_valid : Valid 1316 4 step1316 := by decide +kernel
private def step1320 : ℤ × ℤ := contributions% 1320 4
private theorem step1320_valid : Valid 1320 4 step1320 := by decide +kernel
private def step1324 : ℤ × ℤ := contributions% 1324 4
private theorem step1324_valid : Valid 1324 4 step1324 := by decide +kernel
private def step1328 : ℤ × ℤ := contributions% 1328 4
private theorem step1328_valid : Valid 1328 4 step1328 := by decide +kernel
private def step1332 : ℤ × ℤ := contributions% 1332 4
private theorem step1332_valid : Valid 1332 4 step1332 := by decide +kernel
private def step1336 : ℤ × ℤ := contributions% 1336 4
private theorem step1336_valid : Valid 1336 4 step1336 := by decide +kernel
private def step1340 : ℤ × ℤ := contributions% 1340 4
private theorem step1340_valid : Valid 1340 4 step1340 := by decide +kernel
def pair23 : ℤ × ℤ := step1288 + step1292 + step1296 + step1300 + step1304 + step1308 + step1312 + step1316 + step1320 + step1324 + step1328 + step1332 + step1336 + step1340
theorem panel23 : Valid 1288 56 pair23 :=
  (((((((((((((step1288_valid.join step1292_valid).join step1296_valid).join step1300_valid).join step1304_valid).join step1308_valid).join step1312_valid).join step1316_valid).join step1320_valid).join step1324_valid).join step1328_valid).join step1332_valid).join step1336_valid).join step1340_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
