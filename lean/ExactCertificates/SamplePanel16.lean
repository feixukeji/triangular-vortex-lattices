import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 16. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step896 : ℤ × ℤ := contributions% 896 4
private theorem step896_valid : Valid 896 4 step896 := by decide +kernel
private def step900 : ℤ × ℤ := contributions% 900 4
private theorem step900_valid : Valid 900 4 step900 := by decide +kernel
private def step904 : ℤ × ℤ := contributions% 904 4
private theorem step904_valid : Valid 904 4 step904 := by decide +kernel
private def step908 : ℤ × ℤ := contributions% 908 4
private theorem step908_valid : Valid 908 4 step908 := by decide +kernel
private def step912 : ℤ × ℤ := contributions% 912 4
private theorem step912_valid : Valid 912 4 step912 := by decide +kernel
private def step916 : ℤ × ℤ := contributions% 916 4
private theorem step916_valid : Valid 916 4 step916 := by decide +kernel
private def step920 : ℤ × ℤ := contributions% 920 4
private theorem step920_valid : Valid 920 4 step920 := by decide +kernel
private def step924 : ℤ × ℤ := contributions% 924 4
private theorem step924_valid : Valid 924 4 step924 := by decide +kernel
private def step928 : ℤ × ℤ := contributions% 928 4
private theorem step928_valid : Valid 928 4 step928 := by decide +kernel
private def step932 : ℤ × ℤ := contributions% 932 4
private theorem step932_valid : Valid 932 4 step932 := by decide +kernel
private def step936 : ℤ × ℤ := contributions% 936 4
private theorem step936_valid : Valid 936 4 step936 := by decide +kernel
private def step940 : ℤ × ℤ := contributions% 940 4
private theorem step940_valid : Valid 940 4 step940 := by decide +kernel
private def step944 : ℤ × ℤ := contributions% 944 4
private theorem step944_valid : Valid 944 4 step944 := by decide +kernel
private def step948 : ℤ × ℤ := contributions% 948 4
private theorem step948_valid : Valid 948 4 step948 := by decide +kernel
def pair16 : ℤ × ℤ := step896 + step900 + step904 + step908 + step912 + step916 + step920 + step924 + step928 + step932 + step936 + step940 + step944 + step948
theorem panel16 : Valid 896 56 pair16 :=
  (((((((((((((step896_valid.join step900_valid).join step904_valid).join step908_valid).join step912_valid).join step916_valid).join step920_valid).join step924_valid).join step928_valid).join step932_valid).join step936_valid).join step940_valid).join step944_valid).join step948_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
