import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 6. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step336 : ℤ × ℤ := contributions% 336 4
private theorem step336_valid : Valid 336 4 step336 := by decide +kernel
private def step340 : ℤ × ℤ := contributions% 340 4
private theorem step340_valid : Valid 340 4 step340 := by decide +kernel
private def step344 : ℤ × ℤ := contributions% 344 4
private theorem step344_valid : Valid 344 4 step344 := by decide +kernel
private def step348 : ℤ × ℤ := contributions% 348 4
private theorem step348_valid : Valid 348 4 step348 := by decide +kernel
private def step352 : ℤ × ℤ := contributions% 352 4
private theorem step352_valid : Valid 352 4 step352 := by decide +kernel
private def step356 : ℤ × ℤ := contributions% 356 4
private theorem step356_valid : Valid 356 4 step356 := by decide +kernel
private def step360 : ℤ × ℤ := contributions% 360 4
private theorem step360_valid : Valid 360 4 step360 := by decide +kernel
private def step364 : ℤ × ℤ := contributions% 364 4
private theorem step364_valid : Valid 364 4 step364 := by decide +kernel
private def step368 : ℤ × ℤ := contributions% 368 4
private theorem step368_valid : Valid 368 4 step368 := by decide +kernel
private def step372 : ℤ × ℤ := contributions% 372 4
private theorem step372_valid : Valid 372 4 step372 := by decide +kernel
private def step376 : ℤ × ℤ := contributions% 376 4
private theorem step376_valid : Valid 376 4 step376 := by decide +kernel
private def step380 : ℤ × ℤ := contributions% 380 4
private theorem step380_valid : Valid 380 4 step380 := by decide +kernel
private def step384 : ℤ × ℤ := contributions% 384 4
private theorem step384_valid : Valid 384 4 step384 := by decide +kernel
private def step388 : ℤ × ℤ := contributions% 388 4
private theorem step388_valid : Valid 388 4 step388 := by decide +kernel
def pair6 : ℤ × ℤ := step336 + step340 + step344 + step348 + step352 + step356 + step360 + step364 + step368 + step372 + step376 + step380 + step384 + step388
theorem panel6 : Valid 336 56 pair6 :=
  (((((((((((((step336_valid.join step340_valid).join step344_valid).join step348_valid).join step352_valid).join step356_valid).join step360_valid).join step364_valid).join step368_valid).join step372_valid).join step376_valid).join step380_valid).join step384_valid).join step388_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
