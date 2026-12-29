import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 9. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step504 : ℤ × ℤ := contributions% 504 4
private theorem step504_valid : Valid 504 4 step504 := by decide +kernel
private def step508 : ℤ × ℤ := contributions% 508 4
private theorem step508_valid : Valid 508 4 step508 := by decide +kernel
private def step512 : ℤ × ℤ := contributions% 512 4
private theorem step512_valid : Valid 512 4 step512 := by decide +kernel
private def step516 : ℤ × ℤ := contributions% 516 4
private theorem step516_valid : Valid 516 4 step516 := by decide +kernel
private def step520 : ℤ × ℤ := contributions% 520 4
private theorem step520_valid : Valid 520 4 step520 := by decide +kernel
private def step524 : ℤ × ℤ := contributions% 524 4
private theorem step524_valid : Valid 524 4 step524 := by decide +kernel
private def step528 : ℤ × ℤ := contributions% 528 4
private theorem step528_valid : Valid 528 4 step528 := by decide +kernel
private def step532 : ℤ × ℤ := contributions% 532 4
private theorem step532_valid : Valid 532 4 step532 := by decide +kernel
private def step536 : ℤ × ℤ := contributions% 536 4
private theorem step536_valid : Valid 536 4 step536 := by decide +kernel
private def step540 : ℤ × ℤ := contributions% 540 4
private theorem step540_valid : Valid 540 4 step540 := by decide +kernel
private def step544 : ℤ × ℤ := contributions% 544 4
private theorem step544_valid : Valid 544 4 step544 := by decide +kernel
private def step548 : ℤ × ℤ := contributions% 548 4
private theorem step548_valid : Valid 548 4 step548 := by decide +kernel
private def step552 : ℤ × ℤ := contributions% 552 4
private theorem step552_valid : Valid 552 4 step552 := by decide +kernel
private def step556 : ℤ × ℤ := contributions% 556 4
private theorem step556_valid : Valid 556 4 step556 := by decide +kernel
def pair9 : ℤ × ℤ := step504 + step508 + step512 + step516 + step520 + step524 + step528 + step532 + step536 + step540 + step544 + step548 + step552 + step556
theorem panel9 : Valid 504 56 pair9 :=
  (((((((((((((step504_valid.join step508_valid).join step512_valid).join step516_valid).join step520_valid).join step524_valid).join step528_valid).join step532_valid).join step536_valid).join step540_valid).join step544_valid).join step548_valid).join step552_valid).join step556_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
