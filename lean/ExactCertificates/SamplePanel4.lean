import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 4. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step224 : ℤ × ℤ := contributions% 224 4
private theorem step224_valid : Valid 224 4 step224 := by decide +kernel
private def step228 : ℤ × ℤ := contributions% 228 4
private theorem step228_valid : Valid 228 4 step228 := by decide +kernel
private def step232 : ℤ × ℤ := contributions% 232 4
private theorem step232_valid : Valid 232 4 step232 := by decide +kernel
private def step236 : ℤ × ℤ := contributions% 236 4
private theorem step236_valid : Valid 236 4 step236 := by decide +kernel
private def step240 : ℤ × ℤ := contributions% 240 4
private theorem step240_valid : Valid 240 4 step240 := by decide +kernel
private def step244 : ℤ × ℤ := contributions% 244 4
private theorem step244_valid : Valid 244 4 step244 := by decide +kernel
private def step248 : ℤ × ℤ := contributions% 248 4
private theorem step248_valid : Valid 248 4 step248 := by decide +kernel
private def step252 : ℤ × ℤ := contributions% 252 4
private theorem step252_valid : Valid 252 4 step252 := by decide +kernel
private def step256 : ℤ × ℤ := contributions% 256 4
private theorem step256_valid : Valid 256 4 step256 := by decide +kernel
private def step260 : ℤ × ℤ := contributions% 260 4
private theorem step260_valid : Valid 260 4 step260 := by decide +kernel
private def step264 : ℤ × ℤ := contributions% 264 4
private theorem step264_valid : Valid 264 4 step264 := by decide +kernel
private def step268 : ℤ × ℤ := contributions% 268 4
private theorem step268_valid : Valid 268 4 step268 := by decide +kernel
private def step272 : ℤ × ℤ := contributions% 272 4
private theorem step272_valid : Valid 272 4 step272 := by decide +kernel
private def step276 : ℤ × ℤ := contributions% 276 4
private theorem step276_valid : Valid 276 4 step276 := by decide +kernel
def pair4 : ℤ × ℤ := step224 + step228 + step232 + step236 + step240 + step244 + step248 + step252 + step256 + step260 + step264 + step268 + step272 + step276
theorem panel4 : Valid 224 56 pair4 :=
  (((((((((((((step224_valid.join step228_valid).join step232_valid).join step236_valid).join step240_valid).join step244_valid).join step248_valid).join step252_valid).join step256_valid).join step260_valid).join step264_valid).join step268_valid).join step272_valid).join step276_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
