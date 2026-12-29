import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 1. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step56 : ℤ × ℤ := contributions% 56 4
private theorem step56_valid : Valid 56 4 step56 := by decide +kernel
private def step60 : ℤ × ℤ := contributions% 60 4
private theorem step60_valid : Valid 60 4 step60 := by decide +kernel
private def step64 : ℤ × ℤ := contributions% 64 4
private theorem step64_valid : Valid 64 4 step64 := by decide +kernel
private def step68 : ℤ × ℤ := contributions% 68 4
private theorem step68_valid : Valid 68 4 step68 := by decide +kernel
private def step72 : ℤ × ℤ := contributions% 72 4
private theorem step72_valid : Valid 72 4 step72 := by decide +kernel
private def step76 : ℤ × ℤ := contributions% 76 4
private theorem step76_valid : Valid 76 4 step76 := by decide +kernel
private def step80 : ℤ × ℤ := contributions% 80 4
private theorem step80_valid : Valid 80 4 step80 := by decide +kernel
private def step84 : ℤ × ℤ := contributions% 84 4
private theorem step84_valid : Valid 84 4 step84 := by decide +kernel
private def step88 : ℤ × ℤ := contributions% 88 4
private theorem step88_valid : Valid 88 4 step88 := by decide +kernel
private def step92 : ℤ × ℤ := contributions% 92 4
private theorem step92_valid : Valid 92 4 step92 := by decide +kernel
private def step96 : ℤ × ℤ := contributions% 96 4
private theorem step96_valid : Valid 96 4 step96 := by decide +kernel
private def step100 : ℤ × ℤ := contributions% 100 4
private theorem step100_valid : Valid 100 4 step100 := by decide +kernel
private def step104 : ℤ × ℤ := contributions% 104 4
private theorem step104_valid : Valid 104 4 step104 := by decide +kernel
private def step108 : ℤ × ℤ := contributions% 108 4
private theorem step108_valid : Valid 108 4 step108 := by decide +kernel
def pair1 : ℤ × ℤ := step56 + step60 + step64 + step68 + step72 + step76 + step80 + step84 + step88 + step92 + step96 + step100 + step104 + step108
theorem panel1 : Valid 56 56 pair1 :=
  (((((((((((((step56_valid.join step60_valid).join step64_valid).join step68_valid).join step72_valid).join step76_valid).join step80_valid).join step84_valid).join step88_valid).join step92_valid).join step96_valid).join step100_valid).join step104_valid).join step108_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
