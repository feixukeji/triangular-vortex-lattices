import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 3. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step168 : ℤ × ℤ := contributions% 168 4
private theorem step168_valid : Valid 168 4 step168 := by decide +kernel
private def step172 : ℤ × ℤ := contributions% 172 4
private theorem step172_valid : Valid 172 4 step172 := by decide +kernel
private def step176 : ℤ × ℤ := contributions% 176 4
private theorem step176_valid : Valid 176 4 step176 := by decide +kernel
private def step180 : ℤ × ℤ := contributions% 180 4
private theorem step180_valid : Valid 180 4 step180 := by decide +kernel
private def step184 : ℤ × ℤ := contributions% 184 4
private theorem step184_valid : Valid 184 4 step184 := by decide +kernel
private def step188 : ℤ × ℤ := contributions% 188 4
private theorem step188_valid : Valid 188 4 step188 := by decide +kernel
private def step192 : ℤ × ℤ := contributions% 192 4
private theorem step192_valid : Valid 192 4 step192 := by decide +kernel
private def step196 : ℤ × ℤ := contributions% 196 4
private theorem step196_valid : Valid 196 4 step196 := by decide +kernel
private def step200 : ℤ × ℤ := contributions% 200 4
private theorem step200_valid : Valid 200 4 step200 := by decide +kernel
private def step204 : ℤ × ℤ := contributions% 204 4
private theorem step204_valid : Valid 204 4 step204 := by decide +kernel
private def step208 : ℤ × ℤ := contributions% 208 4
private theorem step208_valid : Valid 208 4 step208 := by decide +kernel
private def step212 : ℤ × ℤ := contributions% 212 4
private theorem step212_valid : Valid 212 4 step212 := by decide +kernel
private def step216 : ℤ × ℤ := contributions% 216 4
private theorem step216_valid : Valid 216 4 step216 := by decide +kernel
private def step220 : ℤ × ℤ := contributions% 220 4
private theorem step220_valid : Valid 220 4 step220 := by decide +kernel
def pair3 : ℤ × ℤ := step168 + step172 + step176 + step180 + step184 + step188 + step192 + step196 + step200 + step204 + step208 + step212 + step216 + step220
theorem panel3 : Valid 168 56 pair3 :=
  (((((((((((((step168_valid.join step172_valid).join step176_valid).join step180_valid).join step184_valid).join step188_valid).join step192_valid).join step196_valid).join step200_valid).join step204_valid).join step208_valid).join step212_valid).join step216_valid).join step220_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
