import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 20. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1120 : ℤ × ℤ := contributions% 1120 4
private theorem step1120_valid : Valid 1120 4 step1120 := by decide +kernel
private def step1124 : ℤ × ℤ := contributions% 1124 4
private theorem step1124_valid : Valid 1124 4 step1124 := by decide +kernel
private def step1128 : ℤ × ℤ := contributions% 1128 4
private theorem step1128_valid : Valid 1128 4 step1128 := by decide +kernel
private def step1132 : ℤ × ℤ := contributions% 1132 4
private theorem step1132_valid : Valid 1132 4 step1132 := by decide +kernel
private def step1136 : ℤ × ℤ := contributions% 1136 4
private theorem step1136_valid : Valid 1136 4 step1136 := by decide +kernel
private def step1140 : ℤ × ℤ := contributions% 1140 4
private theorem step1140_valid : Valid 1140 4 step1140 := by decide +kernel
private def step1144 : ℤ × ℤ := contributions% 1144 4
private theorem step1144_valid : Valid 1144 4 step1144 := by decide +kernel
private def step1148 : ℤ × ℤ := contributions% 1148 4
private theorem step1148_valid : Valid 1148 4 step1148 := by decide +kernel
private def step1152 : ℤ × ℤ := contributions% 1152 4
private theorem step1152_valid : Valid 1152 4 step1152 := by decide +kernel
private def step1156 : ℤ × ℤ := contributions% 1156 4
private theorem step1156_valid : Valid 1156 4 step1156 := by decide +kernel
private def step1160 : ℤ × ℤ := contributions% 1160 4
private theorem step1160_valid : Valid 1160 4 step1160 := by decide +kernel
private def step1164 : ℤ × ℤ := contributions% 1164 4
private theorem step1164_valid : Valid 1164 4 step1164 := by decide +kernel
private def step1168 : ℤ × ℤ := contributions% 1168 4
private theorem step1168_valid : Valid 1168 4 step1168 := by decide +kernel
private def step1172 : ℤ × ℤ := contributions% 1172 4
private theorem step1172_valid : Valid 1172 4 step1172 := by decide +kernel
def pair20 : ℤ × ℤ := step1120 + step1124 + step1128 + step1132 + step1136 + step1140 + step1144 + step1148 + step1152 + step1156 + step1160 + step1164 + step1168 + step1172
theorem panel20 : Valid 1120 56 pair20 :=
  (((((((((((((step1120_valid.join step1124_valid).join step1128_valid).join step1132_valid).join step1136_valid).join step1140_valid).join step1144_valid).join step1148_valid).join step1152_valid).join step1156_valid).join step1160_valid).join step1164_valid).join step1168_valid).join step1172_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
