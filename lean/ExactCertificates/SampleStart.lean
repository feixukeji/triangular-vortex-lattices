import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 0. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step0 : ℤ × ℤ := contributions% 0 4
private theorem step0_valid : Valid 0 4 step0 := by decide +kernel
private def step4 : ℤ × ℤ := contributions% 4 4
private theorem step4_valid : Valid 4 4 step4 := by decide +kernel
private def step8 : ℤ × ℤ := contributions% 8 4
private theorem step8_valid : Valid 8 4 step8 := by decide +kernel
private def step12 : ℤ × ℤ := contributions% 12 4
private theorem step12_valid : Valid 12 4 step12 := by decide +kernel
private def step16 : ℤ × ℤ := contributions% 16 4
private theorem step16_valid : Valid 16 4 step16 := by decide +kernel
private def step20 : ℤ × ℤ := contributions% 20 4
private theorem step20_valid : Valid 20 4 step20 := by decide +kernel
private def step24 : ℤ × ℤ := contributions% 24 4
private theorem step24_valid : Valid 24 4 step24 := by decide +kernel
private def step28 : ℤ × ℤ := contributions% 28 4
private theorem step28_valid : Valid 28 4 step28 := by decide +kernel
private def step32 : ℤ × ℤ := contributions% 32 4
private theorem step32_valid : Valid 32 4 step32 := by decide +kernel
private def step36 : ℤ × ℤ := contributions% 36 4
private theorem step36_valid : Valid 36 4 step36 := by decide +kernel
private def step40 : ℤ × ℤ := contributions% 40 4
private theorem step40_valid : Valid 40 4 step40 := by decide +kernel
private def step44 : ℤ × ℤ := contributions% 44 4
private theorem step44_valid : Valid 44 4 step44 := by decide +kernel
private def step48 : ℤ × ℤ := contributions% 48 4
private theorem step48_valid : Valid 48 4 step48 := by decide +kernel
private def step52 : ℤ × ℤ := contributions% 52 4
private theorem step52_valid : Valid 52 4 step52 := by decide +kernel
def pair0 : ℤ × ℤ := step0 + step4 + step8 + step12 + step16 + step20 + step24 + step28 + step32 + step36 + step40 + step44 + step48 + step52
theorem panel0 : Valid 0 56 pair0 :=
  (((((((((((((step0_valid.join step4_valid).join step8_valid).join step12_valid).join step16_valid).join step20_valid).join step24_valid).join step28_valid).join step32_valid).join step36_valid).join step40_valid).join step44_valid).join step48_valid).join step52_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
