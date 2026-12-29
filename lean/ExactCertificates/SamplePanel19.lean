import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 19. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1064 : ℤ × ℤ := contributions% 1064 4
private theorem step1064_valid : Valid 1064 4 step1064 := by decide +kernel
private def step1068 : ℤ × ℤ := contributions% 1068 4
private theorem step1068_valid : Valid 1068 4 step1068 := by decide +kernel
private def step1072 : ℤ × ℤ := contributions% 1072 4
private theorem step1072_valid : Valid 1072 4 step1072 := by decide +kernel
private def step1076 : ℤ × ℤ := contributions% 1076 4
private theorem step1076_valid : Valid 1076 4 step1076 := by decide +kernel
private def step1080 : ℤ × ℤ := contributions% 1080 4
private theorem step1080_valid : Valid 1080 4 step1080 := by decide +kernel
private def step1084 : ℤ × ℤ := contributions% 1084 4
private theorem step1084_valid : Valid 1084 4 step1084 := by decide +kernel
private def step1088 : ℤ × ℤ := contributions% 1088 4
private theorem step1088_valid : Valid 1088 4 step1088 := by decide +kernel
private def step1092 : ℤ × ℤ := contributions% 1092 4
private theorem step1092_valid : Valid 1092 4 step1092 := by decide +kernel
private def step1096 : ℤ × ℤ := contributions% 1096 4
private theorem step1096_valid : Valid 1096 4 step1096 := by decide +kernel
private def step1100 : ℤ × ℤ := contributions% 1100 4
private theorem step1100_valid : Valid 1100 4 step1100 := by decide +kernel
private def step1104 : ℤ × ℤ := contributions% 1104 4
private theorem step1104_valid : Valid 1104 4 step1104 := by decide +kernel
private def step1108 : ℤ × ℤ := contributions% 1108 4
private theorem step1108_valid : Valid 1108 4 step1108 := by decide +kernel
private def step1112 : ℤ × ℤ := contributions% 1112 4
private theorem step1112_valid : Valid 1112 4 step1112 := by decide +kernel
private def step1116 : ℤ × ℤ := contributions% 1116 4
private theorem step1116_valid : Valid 1116 4 step1116 := by decide +kernel
def pair19 : ℤ × ℤ := step1064 + step1068 + step1072 + step1076 + step1080 + step1084 + step1088 + step1092 + step1096 + step1100 + step1104 + step1108 + step1112 + step1116
theorem panel19 : Valid 1064 56 pair19 :=
  (((((((((((((step1064_valid.join step1068_valid).join step1072_valid).join step1076_valid).join step1080_valid).join step1084_valid).join step1088_valid).join step1092_valid).join step1096_valid).join step1100_valid).join step1104_valid).join step1108_valid).join step1112_valid).join step1116_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
