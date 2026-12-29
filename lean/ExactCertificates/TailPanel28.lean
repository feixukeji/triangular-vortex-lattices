import ExactCertificates.TailTable
import Lean

/-! Kernel checks for large interpolation nodes on panel 28. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "computeTail% " a:num n:num : term => do
  return toExpr (tailContribution a.getNat n.getNat)
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

private def tailStep336 : TailData := computeTail% 336 4
private theorem tailStep336_valid : TailValid 336 4 tailStep336 := by decide +kernel
private def tailStep340 : TailData := computeTail% 340 4
private theorem tailStep340_valid : TailValid 340 4 tailStep340 := by decide +kernel
private def tailStep344 : TailData := computeTail% 344 4
private theorem tailStep344_valid : TailValid 344 4 tailStep344 := by decide +kernel
private def tailStep348 : TailData := computeTail% 348 4
private theorem tailStep348_valid : TailValid 348 4 tailStep348 := by decide +kernel
private def tailStep352 : TailData := computeTail% 352 4
private theorem tailStep352_valid : TailValid 352 4 tailStep352 := by decide +kernel
private def tailStep356 : TailData := computeTail% 356 4
private theorem tailStep356_valid : TailValid 356 4 tailStep356 := by decide +kernel
private def tailStep360 : TailData := computeTail% 360 4
private theorem tailStep360_valid : TailValid 360 4 tailStep360 := by decide +kernel
private def tailStep364 : TailData := computeTail% 364 4
private theorem tailStep364_valid : TailValid 364 4 tailStep364 := by decide +kernel
private def tailStep368 : TailData := computeTail% 368 4
private theorem tailStep368_valid : TailValid 368 4 tailStep368 := by decide +kernel
private def tailStep372 : TailData := computeTail% 372 4
private theorem tailStep372_valid : TailValid 372 4 tailStep372 := by decide +kernel
private def tailStep376 : TailData := computeTail% 376 4
private theorem tailStep376_valid : TailValid 376 4 tailStep376 := by decide +kernel
private def tailStep380 : TailData := computeTail% 380 4
private theorem tailStep380_valid : TailValid 380 4 tailStep380 := by decide +kernel
private def tailStep384 : TailData := computeTail% 384 4
private theorem tailStep384_valid : TailValid 384 4 tailStep384 := by decide +kernel
private def tailStep388 : TailData := computeTail% 388 4
private theorem tailStep388_valid : TailValid 388 4 tailStep388 := by decide +kernel

def tailPair28 : TailData :=
  tailStep336 +
  tailStep340 +
  tailStep344 +
  tailStep348 +
  tailStep352 +
  tailStep356 +
  tailStep360 +
  tailStep364 +
  tailStep368 +
  tailStep372 +
  tailStep376 +
  tailStep380 +
  tailStep384 +
  tailStep388

theorem tailPanel28 : TailValid 336 56 tailPair28 :=
  (((((((((((((tailStep336_valid.join
    tailStep340_valid).join
    tailStep344_valid).join
    tailStep348_valid).join
    tailStep352_valid).join
    tailStep356_valid).join
    tailStep360_valid).join
    tailStep364_valid).join
    tailStep368_valid).join
    tailStep372_valid).join
    tailStep376_valid).join
    tailStep380_valid).join
    tailStep384_valid).join
    tailStep388_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

