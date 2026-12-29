import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 18. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1008 : ℤ × ℤ := contributions% 1008 4
private theorem step1008_valid : Valid 1008 4 step1008 := by decide +kernel
private def step1012 : ℤ × ℤ := contributions% 1012 4
private theorem step1012_valid : Valid 1012 4 step1012 := by decide +kernel
private def step1016 : ℤ × ℤ := contributions% 1016 4
private theorem step1016_valid : Valid 1016 4 step1016 := by decide +kernel
private def step1020 : ℤ × ℤ := contributions% 1020 4
private theorem step1020_valid : Valid 1020 4 step1020 := by decide +kernel
private def step1024 : ℤ × ℤ := contributions% 1024 4
private theorem step1024_valid : Valid 1024 4 step1024 := by decide +kernel
private def step1028 : ℤ × ℤ := contributions% 1028 4
private theorem step1028_valid : Valid 1028 4 step1028 := by decide +kernel
private def step1032 : ℤ × ℤ := contributions% 1032 4
private theorem step1032_valid : Valid 1032 4 step1032 := by decide +kernel
private def step1036 : ℤ × ℤ := contributions% 1036 4
private theorem step1036_valid : Valid 1036 4 step1036 := by decide +kernel
private def step1040 : ℤ × ℤ := contributions% 1040 4
private theorem step1040_valid : Valid 1040 4 step1040 := by decide +kernel
private def step1044 : ℤ × ℤ := contributions% 1044 4
private theorem step1044_valid : Valid 1044 4 step1044 := by decide +kernel
private def step1048 : ℤ × ℤ := contributions% 1048 4
private theorem step1048_valid : Valid 1048 4 step1048 := by decide +kernel
private def step1052 : ℤ × ℤ := contributions% 1052 4
private theorem step1052_valid : Valid 1052 4 step1052 := by decide +kernel
private def step1056 : ℤ × ℤ := contributions% 1056 4
private theorem step1056_valid : Valid 1056 4 step1056 := by decide +kernel
private def step1060 : ℤ × ℤ := contributions% 1060 4
private theorem step1060_valid : Valid 1060 4 step1060 := by decide +kernel
def pair18 : ℤ × ℤ := step1008 + step1012 + step1016 + step1020 + step1024 + step1028 + step1032 + step1036 + step1040 + step1044 + step1048 + step1052 + step1056 + step1060
theorem panel18 : Valid 1008 56 pair18 :=
  (((((((((((((step1008_valid.join step1012_valid).join step1016_valid).join step1020_valid).join step1024_valid).join step1028_valid).join step1032_valid).join step1036_valid).join step1040_valid).join step1044_valid).join step1048_valid).join step1052_valid).join step1056_valid).join step1060_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
