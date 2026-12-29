import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 5. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step280 : ℤ × ℤ := contributions% 280 4
private theorem step280_valid : Valid 280 4 step280 := by decide +kernel
private def step284 : ℤ × ℤ := contributions% 284 4
private theorem step284_valid : Valid 284 4 step284 := by decide +kernel
private def step288 : ℤ × ℤ := contributions% 288 4
private theorem step288_valid : Valid 288 4 step288 := by decide +kernel
private def step292 : ℤ × ℤ := contributions% 292 4
private theorem step292_valid : Valid 292 4 step292 := by decide +kernel
private def step296 : ℤ × ℤ := contributions% 296 4
private theorem step296_valid : Valid 296 4 step296 := by decide +kernel
private def step300 : ℤ × ℤ := contributions% 300 4
private theorem step300_valid : Valid 300 4 step300 := by decide +kernel
private def step304 : ℤ × ℤ := contributions% 304 4
private theorem step304_valid : Valid 304 4 step304 := by decide +kernel
private def step308 : ℤ × ℤ := contributions% 308 4
private theorem step308_valid : Valid 308 4 step308 := by decide +kernel
private def step312 : ℤ × ℤ := contributions% 312 4
private theorem step312_valid : Valid 312 4 step312 := by decide +kernel
private def step316 : ℤ × ℤ := contributions% 316 4
private theorem step316_valid : Valid 316 4 step316 := by decide +kernel
private def step320 : ℤ × ℤ := contributions% 320 4
private theorem step320_valid : Valid 320 4 step320 := by decide +kernel
private def step324 : ℤ × ℤ := contributions% 324 4
private theorem step324_valid : Valid 324 4 step324 := by decide +kernel
private def step328 : ℤ × ℤ := contributions% 328 4
private theorem step328_valid : Valid 328 4 step328 := by decide +kernel
private def step332 : ℤ × ℤ := contributions% 332 4
private theorem step332_valid : Valid 332 4 step332 := by decide +kernel
def pair5 : ℤ × ℤ := step280 + step284 + step288 + step292 + step296 + step300 + step304 + step308 + step312 + step316 + step320 + step324 + step328 + step332
theorem panel5 : Valid 280 56 pair5 :=
  (((((((((((((step280_valid.join step284_valid).join step288_valid).join step292_valid).join step296_valid).join step300_valid).join step304_valid).join step308_valid).join step312_valid).join step316_valid).join step320_valid).join step324_valid).join step328_valid).join step332_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
