import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 13. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step728 : ℤ × ℤ := contributions% 728 4
private theorem step728_valid : Valid 728 4 step728 := by decide +kernel
private def step732 : ℤ × ℤ := contributions% 732 4
private theorem step732_valid : Valid 732 4 step732 := by decide +kernel
private def step736 : ℤ × ℤ := contributions% 736 4
private theorem step736_valid : Valid 736 4 step736 := by decide +kernel
private def step740 : ℤ × ℤ := contributions% 740 4
private theorem step740_valid : Valid 740 4 step740 := by decide +kernel
private def step744 : ℤ × ℤ := contributions% 744 4
private theorem step744_valid : Valid 744 4 step744 := by decide +kernel
private def step748 : ℤ × ℤ := contributions% 748 4
private theorem step748_valid : Valid 748 4 step748 := by decide +kernel
private def step752 : ℤ × ℤ := contributions% 752 4
private theorem step752_valid : Valid 752 4 step752 := by decide +kernel
private def step756 : ℤ × ℤ := contributions% 756 4
private theorem step756_valid : Valid 756 4 step756 := by decide +kernel
private def step760 : ℤ × ℤ := contributions% 760 4
private theorem step760_valid : Valid 760 4 step760 := by decide +kernel
private def step764 : ℤ × ℤ := contributions% 764 4
private theorem step764_valid : Valid 764 4 step764 := by decide +kernel
private def step768 : ℤ × ℤ := contributions% 768 4
private theorem step768_valid : Valid 768 4 step768 := by decide +kernel
private def step772 : ℤ × ℤ := contributions% 772 4
private theorem step772_valid : Valid 772 4 step772 := by decide +kernel
private def step776 : ℤ × ℤ := contributions% 776 4
private theorem step776_valid : Valid 776 4 step776 := by decide +kernel
private def step780 : ℤ × ℤ := contributions% 780 4
private theorem step780_valid : Valid 780 4 step780 := by decide +kernel
def pair13 : ℤ × ℤ := step728 + step732 + step736 + step740 + step744 + step748 + step752 + step756 + step760 + step764 + step768 + step772 + step776 + step780
theorem panel13 : Valid 728 56 pair13 :=
  (((((((((((((step728_valid.join step732_valid).join step736_valid).join step740_valid).join step744_valid).join step748_valid).join step752_valid).join step756_valid).join step760_valid).join step764_valid).join step768_valid).join step772_valid).join step776_valid).join step780_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
