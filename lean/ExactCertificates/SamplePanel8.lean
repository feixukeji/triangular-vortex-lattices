import ExactCertificates.SampleTable
import Lean
/-! Kernel checks for quadrature panel 8. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "contributions% " a:num n:num : term => do
  return toExpr (contribution a.getNat n.getNat)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
private def step448 : ℤ × ℤ := contributions% 448 4
private theorem step448_valid : Valid 448 4 step448 := by decide +kernel
private def step452 : ℤ × ℤ := contributions% 452 4
private theorem step452_valid : Valid 452 4 step452 := by decide +kernel
private def step456 : ℤ × ℤ := contributions% 456 4
private theorem step456_valid : Valid 456 4 step456 := by decide +kernel
private def step460 : ℤ × ℤ := contributions% 460 4
private theorem step460_valid : Valid 460 4 step460 := by decide +kernel
private def step464 : ℤ × ℤ := contributions% 464 4
private theorem step464_valid : Valid 464 4 step464 := by decide +kernel
private def step468 : ℤ × ℤ := contributions% 468 4
private theorem step468_valid : Valid 468 4 step468 := by decide +kernel
private def step472 : ℤ × ℤ := contributions% 472 4
private theorem step472_valid : Valid 472 4 step472 := by decide +kernel
private def step476 : ℤ × ℤ := contributions% 476 4
private theorem step476_valid : Valid 476 4 step476 := by decide +kernel
private def step480 : ℤ × ℤ := contributions% 480 4
private theorem step480_valid : Valid 480 4 step480 := by decide +kernel
private def step484 : ℤ × ℤ := contributions% 484 4
private theorem step484_valid : Valid 484 4 step484 := by decide +kernel
private def step488 : ℤ × ℤ := contributions% 488 4
private theorem step488_valid : Valid 488 4 step488 := by decide +kernel
private def step492 : ℤ × ℤ := contributions% 492 4
private theorem step492_valid : Valid 492 4 step492 := by decide +kernel
private def step496 : ℤ × ℤ := contributions% 496 4
private theorem step496_valid : Valid 496 4 step496 := by decide +kernel
private def step500 : ℤ × ℤ := contributions% 500 4
private theorem step500_valid : Valid 500 4 step500 := by decide +kernel
def pair8 : ℤ × ℤ := step448 + step452 + step456 + step460 + step464 + step468 + step472 + step476 + step480 + step484 + step488 + step492 + step496 + step500
theorem panel8 : Valid 448 56 pair8 :=
  (((((((((((((step448_valid.join step452_valid).join step456_valid).join step460_valid).join step464_valid).join step468_valid).join step472_valid).join step476_valid).join step480_valid).join step484_valid).join step488_valid).join step492_valid).join step496_valid).join step500_valid)
end TriangularVortexLattices.ExactCertificates.Bounds
