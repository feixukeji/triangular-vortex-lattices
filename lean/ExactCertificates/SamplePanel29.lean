import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 29. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step1624 : ℤ × ℤ := contributions% 1624 4
private theorem step1624_valid : Valid 1624 4 step1624 := by decide +kernel
private def step1628 : ℤ × ℤ := contributions% 1628 4
private theorem step1628_valid : Valid 1628 4 step1628 := by decide +kernel
private def step1632 : ℤ × ℤ := contributions% 1632 4
private theorem step1632_valid : Valid 1632 4 step1632 := by decide +kernel
private def step1636 : ℤ × ℤ := contributions% 1636 4
private theorem step1636_valid : Valid 1636 4 step1636 := by decide +kernel
private def step1640 : ℤ × ℤ := contributions% 1640 4
private theorem step1640_valid : Valid 1640 4 step1640 := by decide +kernel
private def step1644 : ℤ × ℤ := contributions% 1644 4
private theorem step1644_valid : Valid 1644 4 step1644 := by decide +kernel
private def step1648 : ℤ × ℤ := contributions% 1648 4
private theorem step1648_valid : Valid 1648 4 step1648 := by decide +kernel
private def step1652 : ℤ × ℤ := contributions% 1652 4
private theorem step1652_valid : Valid 1652 4 step1652 := by decide +kernel
private def step1656 : ℤ × ℤ := contributions% 1656 4
private theorem step1656_valid : Valid 1656 4 step1656 := by decide +kernel
private def step1660 : ℤ × ℤ := contributions% 1660 4
private theorem step1660_valid : Valid 1660 4 step1660 := by decide +kernel
private def step1664 : ℤ × ℤ := contributions% 1664 4
private theorem step1664_valid : Valid 1664 4 step1664 := by decide +kernel
private def step1668 : ℤ × ℤ := contributions% 1668 4
private theorem step1668_valid : Valid 1668 4 step1668 := by decide +kernel
private def step1672 : ℤ × ℤ := contributions% 1672 4
private theorem step1672_valid : Valid 1672 4 step1672 := by decide +kernel
private def step1676 : ℤ × ℤ := contributions% 1676 4
private theorem step1676_valid : Valid 1676 4 step1676 := by decide +kernel
def pair29 : ℤ × ℤ := step1624 + step1628 + step1632 + step1636 + step1640 + step1644 + step1648 + step1652 + step1656 + step1660 + step1664 + step1668 + step1672 + step1676
theorem panel29 : Valid 1624 56 pair29 :=
  (((((((((((((step1624_valid.join step1628_valid).join step1632_valid).join step1636_valid).join step1640_valid).join step1644_valid).join step1648_valid).join step1652_valid).join step1656_valid).join step1660_valid).join step1664_valid).join step1668_valid).join step1672_valid).join step1676_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
