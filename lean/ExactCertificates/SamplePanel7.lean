import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 7. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step392 : ℤ × ℤ := contributions% 392 4
private theorem step392_valid : Valid 392 4 step392 := by decide +kernel
private def step396 : ℤ × ℤ := contributions% 396 4
private theorem step396_valid : Valid 396 4 step396 := by decide +kernel
private def step400 : ℤ × ℤ := contributions% 400 4
private theorem step400_valid : Valid 400 4 step400 := by decide +kernel
private def step404 : ℤ × ℤ := contributions% 404 4
private theorem step404_valid : Valid 404 4 step404 := by decide +kernel
private def step408 : ℤ × ℤ := contributions% 408 4
private theorem step408_valid : Valid 408 4 step408 := by decide +kernel
private def step412 : ℤ × ℤ := contributions% 412 4
private theorem step412_valid : Valid 412 4 step412 := by decide +kernel
private def step416 : ℤ × ℤ := contributions% 416 4
private theorem step416_valid : Valid 416 4 step416 := by decide +kernel
private def step420 : ℤ × ℤ := contributions% 420 4
private theorem step420_valid : Valid 420 4 step420 := by decide +kernel
private def step424 : ℤ × ℤ := contributions% 424 4
private theorem step424_valid : Valid 424 4 step424 := by decide +kernel
private def step428 : ℤ × ℤ := contributions% 428 4
private theorem step428_valid : Valid 428 4 step428 := by decide +kernel
private def step432 : ℤ × ℤ := contributions% 432 4
private theorem step432_valid : Valid 432 4 step432 := by decide +kernel
private def step436 : ℤ × ℤ := contributions% 436 4
private theorem step436_valid : Valid 436 4 step436 := by decide +kernel
private def step440 : ℤ × ℤ := contributions% 440 4
private theorem step440_valid : Valid 440 4 step440 := by decide +kernel
private def step444 : ℤ × ℤ := contributions% 444 4
private theorem step444_valid : Valid 444 4 step444 := by decide +kernel
def pair7 : ℤ × ℤ := step392 + step396 + step400 + step404 + step408 + step412 + step416 + step420 + step424 + step428 + step432 + step436 + step440 + step444
theorem panel7 : Valid 392 56 pair7 :=
  (((((((((((((step392_valid.join step396_valid).join step400_valid).join step404_valid).join step408_valid).join step412_valid).join step416_valid).join step420_valid).join step424_valid).join step428_valid).join step432_valid).join step436_valid).join step440_valid).join step444_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
