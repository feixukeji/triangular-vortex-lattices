import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 22. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1232 : ℤ × ℤ := contributions% 1232 4
private theorem step1232_valid : Valid 1232 4 step1232 := by decide +kernel
private def step1236 : ℤ × ℤ := contributions% 1236 4
private theorem step1236_valid : Valid 1236 4 step1236 := by decide +kernel
private def step1240 : ℤ × ℤ := contributions% 1240 4
private theorem step1240_valid : Valid 1240 4 step1240 := by decide +kernel
private def step1244 : ℤ × ℤ := contributions% 1244 4
private theorem step1244_valid : Valid 1244 4 step1244 := by decide +kernel
private def step1248 : ℤ × ℤ := contributions% 1248 4
private theorem step1248_valid : Valid 1248 4 step1248 := by decide +kernel
private def step1252 : ℤ × ℤ := contributions% 1252 4
private theorem step1252_valid : Valid 1252 4 step1252 := by decide +kernel
private def step1256 : ℤ × ℤ := contributions% 1256 4
private theorem step1256_valid : Valid 1256 4 step1256 := by decide +kernel
private def step1260 : ℤ × ℤ := contributions% 1260 4
private theorem step1260_valid : Valid 1260 4 step1260 := by decide +kernel
private def step1264 : ℤ × ℤ := contributions% 1264 4
private theorem step1264_valid : Valid 1264 4 step1264 := by decide +kernel
private def step1268 : ℤ × ℤ := contributions% 1268 4
private theorem step1268_valid : Valid 1268 4 step1268 := by decide +kernel
private def step1272 : ℤ × ℤ := contributions% 1272 4
private theorem step1272_valid : Valid 1272 4 step1272 := by decide +kernel
private def step1276 : ℤ × ℤ := contributions% 1276 4
private theorem step1276_valid : Valid 1276 4 step1276 := by decide +kernel
private def step1280 : ℤ × ℤ := contributions% 1280 4
private theorem step1280_valid : Valid 1280 4 step1280 := by decide +kernel
private def step1284 : ℤ × ℤ := contributions% 1284 4
private theorem step1284_valid : Valid 1284 4 step1284 := by decide +kernel
def pair22 : ℤ × ℤ := step1232 + step1236 + step1240 + step1244 + step1248 + step1252 + step1256 + step1260 + step1264 + step1268 + step1272 + step1276 + step1280 + step1284
theorem panel22 : Valid 1232 56 pair22 :=
  (((((((((((((step1232_valid.join step1236_valid).join step1240_valid).join step1244_valid).join step1248_valid).join step1252_valid).join step1256_valid).join step1260_valid).join step1264_valid).join step1268_valid).join step1272_valid).join step1276_valid).join step1280_valid).join step1284_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
