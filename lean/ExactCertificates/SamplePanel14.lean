import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 14. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step784 : ℤ × ℤ := contributions% 784 4
private theorem step784_valid : Valid 784 4 step784 := by decide +kernel
private def step788 : ℤ × ℤ := contributions% 788 4
private theorem step788_valid : Valid 788 4 step788 := by decide +kernel
private def step792 : ℤ × ℤ := contributions% 792 4
private theorem step792_valid : Valid 792 4 step792 := by decide +kernel
private def step796 : ℤ × ℤ := contributions% 796 4
private theorem step796_valid : Valid 796 4 step796 := by decide +kernel
private def step800 : ℤ × ℤ := contributions% 800 4
private theorem step800_valid : Valid 800 4 step800 := by decide +kernel
private def step804 : ℤ × ℤ := contributions% 804 4
private theorem step804_valid : Valid 804 4 step804 := by decide +kernel
private def step808 : ℤ × ℤ := contributions% 808 4
private theorem step808_valid : Valid 808 4 step808 := by decide +kernel
private def step812 : ℤ × ℤ := contributions% 812 4
private theorem step812_valid : Valid 812 4 step812 := by decide +kernel
private def step816 : ℤ × ℤ := contributions% 816 4
private theorem step816_valid : Valid 816 4 step816 := by decide +kernel
private def step820 : ℤ × ℤ := contributions% 820 4
private theorem step820_valid : Valid 820 4 step820 := by decide +kernel
private def step824 : ℤ × ℤ := contributions% 824 4
private theorem step824_valid : Valid 824 4 step824 := by decide +kernel
private def step828 : ℤ × ℤ := contributions% 828 4
private theorem step828_valid : Valid 828 4 step828 := by decide +kernel
private def step832 : ℤ × ℤ := contributions% 832 4
private theorem step832_valid : Valid 832 4 step832 := by decide +kernel
private def step836 : ℤ × ℤ := contributions% 836 4
private theorem step836_valid : Valid 836 4 step836 := by decide +kernel
def pair14 : ℤ × ℤ := step784 + step788 + step792 + step796 + step800 + step804 + step808 + step812 + step816 + step820 + step824 + step828 + step832 + step836
theorem panel14 : Valid 784 56 pair14 :=
  (((((((((((((step784_valid.join step788_valid).join step792_valid).join step796_valid).join step800_valid).join step804_valid).join step808_valid).join step812_valid).join step816_valid).join step820_valid).join step824_valid).join step828_valid).join step832_valid).join step836_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
