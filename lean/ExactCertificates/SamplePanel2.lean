import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 2. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step112 : ℤ × ℤ := contributions% 112 4
private theorem step112_valid : Valid 112 4 step112 := by decide +kernel
private def step116 : ℤ × ℤ := contributions% 116 4
private theorem step116_valid : Valid 116 4 step116 := by decide +kernel
private def step120 : ℤ × ℤ := contributions% 120 4
private theorem step120_valid : Valid 120 4 step120 := by decide +kernel
private def step124 : ℤ × ℤ := contributions% 124 4
private theorem step124_valid : Valid 124 4 step124 := by decide +kernel
private def step128 : ℤ × ℤ := contributions% 128 4
private theorem step128_valid : Valid 128 4 step128 := by decide +kernel
private def step132 : ℤ × ℤ := contributions% 132 4
private theorem step132_valid : Valid 132 4 step132 := by decide +kernel
private def step136 : ℤ × ℤ := contributions% 136 4
private theorem step136_valid : Valid 136 4 step136 := by decide +kernel
private def step140 : ℤ × ℤ := contributions% 140 4
private theorem step140_valid : Valid 140 4 step140 := by decide +kernel
private def step144 : ℤ × ℤ := contributions% 144 4
private theorem step144_valid : Valid 144 4 step144 := by decide +kernel
private def step148 : ℤ × ℤ := contributions% 148 4
private theorem step148_valid : Valid 148 4 step148 := by decide +kernel
private def step152 : ℤ × ℤ := contributions% 152 4
private theorem step152_valid : Valid 152 4 step152 := by decide +kernel
private def step156 : ℤ × ℤ := contributions% 156 4
private theorem step156_valid : Valid 156 4 step156 := by decide +kernel
private def step160 : ℤ × ℤ := contributions% 160 4
private theorem step160_valid : Valid 160 4 step160 := by decide +kernel
private def step164 : ℤ × ℤ := contributions% 164 4
private theorem step164_valid : Valid 164 4 step164 := by decide +kernel
def pair2 : ℤ × ℤ := step112 + step116 + step120 + step124 + step128 + step132 + step136 + step140 + step144 + step148 + step152 + step156 + step160 + step164
theorem panel2 : Valid 112 56 pair2 :=
  (((((((((((((step112_valid.join step116_valid).join step120_valid).join step124_valid).join step128_valid).join step132_valid).join step136_valid).join step140_valid).join step144_valid).join step148_valid).join step152_valid).join step156_valid).join step160_valid).join step164_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
