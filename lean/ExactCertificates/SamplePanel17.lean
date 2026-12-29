import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 17. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step952 : ℤ × ℤ := contributions% 952 4
private theorem step952_valid : Valid 952 4 step952 := by decide +kernel
private def step956 : ℤ × ℤ := contributions% 956 4
private theorem step956_valid : Valid 956 4 step956 := by decide +kernel
private def step960 : ℤ × ℤ := contributions% 960 4
private theorem step960_valid : Valid 960 4 step960 := by decide +kernel
private def step964 : ℤ × ℤ := contributions% 964 4
private theorem step964_valid : Valid 964 4 step964 := by decide +kernel
private def step968 : ℤ × ℤ := contributions% 968 4
private theorem step968_valid : Valid 968 4 step968 := by decide +kernel
private def step972 : ℤ × ℤ := contributions% 972 4
private theorem step972_valid : Valid 972 4 step972 := by decide +kernel
private def step976 : ℤ × ℤ := contributions% 976 4
private theorem step976_valid : Valid 976 4 step976 := by decide +kernel
private def step980 : ℤ × ℤ := contributions% 980 4
private theorem step980_valid : Valid 980 4 step980 := by decide +kernel
private def step984 : ℤ × ℤ := contributions% 984 4
private theorem step984_valid : Valid 984 4 step984 := by decide +kernel
private def step988 : ℤ × ℤ := contributions% 988 4
private theorem step988_valid : Valid 988 4 step988 := by decide +kernel
private def step992 : ℤ × ℤ := contributions% 992 4
private theorem step992_valid : Valid 992 4 step992 := by decide +kernel
private def step996 : ℤ × ℤ := contributions% 996 4
private theorem step996_valid : Valid 996 4 step996 := by decide +kernel
private def step1000 : ℤ × ℤ := contributions% 1000 4
private theorem step1000_valid : Valid 1000 4 step1000 := by decide +kernel
private def step1004 : ℤ × ℤ := contributions% 1004 4
private theorem step1004_valid : Valid 1004 4 step1004 := by decide +kernel
def pair17 : ℤ × ℤ := step952 + step956 + step960 + step964 + step968 + step972 + step976 + step980 + step984 + step988 + step992 + step996 + step1000 + step1004
theorem panel17 : Valid 952 56 pair17 :=
  (((((((((((((step952_valid.join step956_valid).join step960_valid).join step964_valid).join step968_valid).join step972_valid).join step976_valid).join step980_valid).join step984_valid).join step988_valid).join step992_valid).join step996_valid).join step1000_valid).join step1004_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
