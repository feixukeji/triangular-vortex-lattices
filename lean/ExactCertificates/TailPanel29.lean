import ExactCertificates.TailTable
import Lean

/-! Kernel checks for large interpolation nodes on panel 29. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "computeTail% " a:num n:num : term => do
  return toExpr (tailContribution a.getNat n.getNat)
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

private def tailStep392 : TailData := computeTail% 392 4
private theorem tailStep392_valid : TailValid 392 4 tailStep392 := by decide +kernel
private def tailStep396 : TailData := computeTail% 396 4
private theorem tailStep396_valid : TailValid 396 4 tailStep396 := by decide +kernel
private def tailStep400 : TailData := computeTail% 400 4
private theorem tailStep400_valid : TailValid 400 4 tailStep400 := by decide +kernel
private def tailStep404 : TailData := computeTail% 404 4
private theorem tailStep404_valid : TailValid 404 4 tailStep404 := by decide +kernel
private def tailStep408 : TailData := computeTail% 408 4
private theorem tailStep408_valid : TailValid 408 4 tailStep408 := by decide +kernel
private def tailStep412 : TailData := computeTail% 412 4
private theorem tailStep412_valid : TailValid 412 4 tailStep412 := by decide +kernel
private def tailStep416 : TailData := computeTail% 416 4
private theorem tailStep416_valid : TailValid 416 4 tailStep416 := by decide +kernel
private def tailStep420 : TailData := computeTail% 420 4
private theorem tailStep420_valid : TailValid 420 4 tailStep420 := by decide +kernel
private def tailStep424 : TailData := computeTail% 424 4
private theorem tailStep424_valid : TailValid 424 4 tailStep424 := by decide +kernel
private def tailStep428 : TailData := computeTail% 428 4
private theorem tailStep428_valid : TailValid 428 4 tailStep428 := by decide +kernel
private def tailStep432 : TailData := computeTail% 432 4
private theorem tailStep432_valid : TailValid 432 4 tailStep432 := by decide +kernel
private def tailStep436 : TailData := computeTail% 436 4
private theorem tailStep436_valid : TailValid 436 4 tailStep436 := by decide +kernel
private def tailStep440 : TailData := computeTail% 440 4
private theorem tailStep440_valid : TailValid 440 4 tailStep440 := by decide +kernel
private def tailStep444 : TailData := computeTail% 444 4
private theorem tailStep444_valid : TailValid 444 4 tailStep444 := by decide +kernel

def tailPair29 : TailData :=
  tailStep392 +
  tailStep396 +
  tailStep400 +
  tailStep404 +
  tailStep408 +
  tailStep412 +
  tailStep416 +
  tailStep420 +
  tailStep424 +
  tailStep428 +
  tailStep432 +
  tailStep436 +
  tailStep440 +
  tailStep444

theorem tailPanel29 : TailValid 392 56 tailPair29 :=
  (((((((((((((tailStep392_valid.join
    tailStep396_valid).join
    tailStep400_valid).join
    tailStep404_valid).join
    tailStep408_valid).join
    tailStep412_valid).join
    tailStep416_valid).join
    tailStep420_valid).join
    tailStep424_valid).join
    tailStep428_valid).join
    tailStep432_valid).join
    tailStep436_valid).join
    tailStep440_valid).join
    tailStep444_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

