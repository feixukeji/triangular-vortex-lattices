import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 11. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step616 : ℤ × ℤ := contributions% 616 4
private theorem step616_valid : Valid 616 4 step616 := by decide +kernel
private def step620 : ℤ × ℤ := contributions% 620 4
private theorem step620_valid : Valid 620 4 step620 := by decide +kernel
private def step624 : ℤ × ℤ := contributions% 624 4
private theorem step624_valid : Valid 624 4 step624 := by decide +kernel
private def step628 : ℤ × ℤ := contributions% 628 4
private theorem step628_valid : Valid 628 4 step628 := by decide +kernel
private def step632 : ℤ × ℤ := contributions% 632 4
private theorem step632_valid : Valid 632 4 step632 := by decide +kernel
private def step636 : ℤ × ℤ := contributions% 636 4
private theorem step636_valid : Valid 636 4 step636 := by decide +kernel
private def step640 : ℤ × ℤ := contributions% 640 4
private theorem step640_valid : Valid 640 4 step640 := by decide +kernel
private def step644 : ℤ × ℤ := contributions% 644 4
private theorem step644_valid : Valid 644 4 step644 := by decide +kernel
private def step648 : ℤ × ℤ := contributions% 648 4
private theorem step648_valid : Valid 648 4 step648 := by decide +kernel
private def step652 : ℤ × ℤ := contributions% 652 4
private theorem step652_valid : Valid 652 4 step652 := by decide +kernel
private def step656 : ℤ × ℤ := contributions% 656 4
private theorem step656_valid : Valid 656 4 step656 := by decide +kernel
private def step660 : ℤ × ℤ := contributions% 660 4
private theorem step660_valid : Valid 660 4 step660 := by decide +kernel
private def step664 : ℤ × ℤ := contributions% 664 4
private theorem step664_valid : Valid 664 4 step664 := by decide +kernel
private def step668 : ℤ × ℤ := contributions% 668 4
private theorem step668_valid : Valid 668 4 step668 := by decide +kernel
def pair11 : ℤ × ℤ := step616 + step620 + step624 + step628 + step632 + step636 + step640 + step644 + step648 + step652 + step656 + step660 + step664 + step668
theorem panel11 : Valid 616 56 pair11 :=
  (((((((((((((step616_valid.join step620_valid).join step624_valid).join step628_valid).join step632_valid).join step636_valid).join step640_valid).join step644_valid).join step648_valid).join step652_valid).join step656_valid).join step660_valid).join step664_valid).join step668_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
