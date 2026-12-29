import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 21. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1176 : ℤ × ℤ := contributions% 1176 4
private theorem step1176_valid : Valid 1176 4 step1176 := by decide +kernel
private def step1180 : ℤ × ℤ := contributions% 1180 4
private theorem step1180_valid : Valid 1180 4 step1180 := by decide +kernel
private def step1184 : ℤ × ℤ := contributions% 1184 4
private theorem step1184_valid : Valid 1184 4 step1184 := by decide +kernel
private def step1188 : ℤ × ℤ := contributions% 1188 4
private theorem step1188_valid : Valid 1188 4 step1188 := by decide +kernel
private def step1192 : ℤ × ℤ := contributions% 1192 4
private theorem step1192_valid : Valid 1192 4 step1192 := by decide +kernel
private def step1196 : ℤ × ℤ := contributions% 1196 4
private theorem step1196_valid : Valid 1196 4 step1196 := by decide +kernel
private def step1200 : ℤ × ℤ := contributions% 1200 4
private theorem step1200_valid : Valid 1200 4 step1200 := by decide +kernel
private def step1204 : ℤ × ℤ := contributions% 1204 4
private theorem step1204_valid : Valid 1204 4 step1204 := by decide +kernel
private def step1208 : ℤ × ℤ := contributions% 1208 4
private theorem step1208_valid : Valid 1208 4 step1208 := by decide +kernel
private def step1212 : ℤ × ℤ := contributions% 1212 4
private theorem step1212_valid : Valid 1212 4 step1212 := by decide +kernel
private def step1216 : ℤ × ℤ := contributions% 1216 4
private theorem step1216_valid : Valid 1216 4 step1216 := by decide +kernel
private def step1220 : ℤ × ℤ := contributions% 1220 4
private theorem step1220_valid : Valid 1220 4 step1220 := by decide +kernel
private def step1224 : ℤ × ℤ := contributions% 1224 4
private theorem step1224_valid : Valid 1224 4 step1224 := by decide +kernel
private def step1228 : ℤ × ℤ := contributions% 1228 4
private theorem step1228_valid : Valid 1228 4 step1228 := by decide +kernel
def pair21 : ℤ × ℤ := step1176 + step1180 + step1184 + step1188 + step1192 + step1196 + step1200 + step1204 + step1208 + step1212 + step1216 + step1220 + step1224 + step1228
theorem panel21 : Valid 1176 56 pair21 :=
  (((((((((((((step1176_valid.join step1180_valid).join step1184_valid).join step1188_valid).join step1192_valid).join step1196_valid).join step1200_valid).join step1204_valid).join step1208_valid).join step1212_valid).join step1216_valid).join step1220_valid).join step1224_valid).join step1228_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
