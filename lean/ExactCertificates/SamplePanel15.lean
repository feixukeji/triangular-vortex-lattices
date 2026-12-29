import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 15. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step840 : ℤ × ℤ := contributions% 840 4
private theorem step840_valid : Valid 840 4 step840 := by decide +kernel
private def step844 : ℤ × ℤ := contributions% 844 4
private theorem step844_valid : Valid 844 4 step844 := by decide +kernel
private def step848 : ℤ × ℤ := contributions% 848 4
private theorem step848_valid : Valid 848 4 step848 := by decide +kernel
private def step852 : ℤ × ℤ := contributions% 852 4
private theorem step852_valid : Valid 852 4 step852 := by decide +kernel
private def step856 : ℤ × ℤ := contributions% 856 4
private theorem step856_valid : Valid 856 4 step856 := by decide +kernel
private def step860 : ℤ × ℤ := contributions% 860 4
private theorem step860_valid : Valid 860 4 step860 := by decide +kernel
private def step864 : ℤ × ℤ := contributions% 864 4
private theorem step864_valid : Valid 864 4 step864 := by decide +kernel
private def step868 : ℤ × ℤ := contributions% 868 4
private theorem step868_valid : Valid 868 4 step868 := by decide +kernel
private def step872 : ℤ × ℤ := contributions% 872 4
private theorem step872_valid : Valid 872 4 step872 := by decide +kernel
private def step876 : ℤ × ℤ := contributions% 876 4
private theorem step876_valid : Valid 876 4 step876 := by decide +kernel
private def step880 : ℤ × ℤ := contributions% 880 4
private theorem step880_valid : Valid 880 4 step880 := by decide +kernel
private def step884 : ℤ × ℤ := contributions% 884 4
private theorem step884_valid : Valid 884 4 step884 := by decide +kernel
private def step888 : ℤ × ℤ := contributions% 888 4
private theorem step888_valid : Valid 888 4 step888 := by decide +kernel
private def step892 : ℤ × ℤ := contributions% 892 4
private theorem step892_valid : Valid 892 4 step892 := by decide +kernel
def pair15 : ℤ × ℤ := step840 + step844 + step848 + step852 + step856 + step860 + step864 + step868 + step872 + step876 + step880 + step884 + step888 + step892
theorem panel15 : Valid 840 56 pair15 :=
  (((((((((((((step840_valid.join step844_valid).join step848_valid).join step852_valid).join step856_valid).join step860_valid).join step864_valid).join step868_valid).join step872_valid).join step876_valid).join step880_valid).join step884_valid).join step888_valid).join step892_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
