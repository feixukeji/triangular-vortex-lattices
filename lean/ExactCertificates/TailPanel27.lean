import ExactCertificates.TailTable
import Lean

/-! Kernel checks for large interpolation nodes on panel 27. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "computeTail% " a:num n:num : term => do
  return toExpr (tailContribution a.getNat n.getNat)
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

private def tailStep280 : TailData := computeTail% 280 4
private theorem tailStep280_valid : TailValid 280 4 tailStep280 := by decide +kernel
private def tailStep284 : TailData := computeTail% 284 4
private theorem tailStep284_valid : TailValid 284 4 tailStep284 := by decide +kernel
private def tailStep288 : TailData := computeTail% 288 4
private theorem tailStep288_valid : TailValid 288 4 tailStep288 := by decide +kernel
private def tailStep292 : TailData := computeTail% 292 4
private theorem tailStep292_valid : TailValid 292 4 tailStep292 := by decide +kernel
private def tailStep296 : TailData := computeTail% 296 4
private theorem tailStep296_valid : TailValid 296 4 tailStep296 := by decide +kernel
private def tailStep300 : TailData := computeTail% 300 4
private theorem tailStep300_valid : TailValid 300 4 tailStep300 := by decide +kernel
private def tailStep304 : TailData := computeTail% 304 4
private theorem tailStep304_valid : TailValid 304 4 tailStep304 := by decide +kernel
private def tailStep308 : TailData := computeTail% 308 4
private theorem tailStep308_valid : TailValid 308 4 tailStep308 := by decide +kernel
private def tailStep312 : TailData := computeTail% 312 4
private theorem tailStep312_valid : TailValid 312 4 tailStep312 := by decide +kernel
private def tailStep316 : TailData := computeTail% 316 4
private theorem tailStep316_valid : TailValid 316 4 tailStep316 := by decide +kernel
private def tailStep320 : TailData := computeTail% 320 4
private theorem tailStep320_valid : TailValid 320 4 tailStep320 := by decide +kernel
private def tailStep324 : TailData := computeTail% 324 4
private theorem tailStep324_valid : TailValid 324 4 tailStep324 := by decide +kernel
private def tailStep328 : TailData := computeTail% 328 4
private theorem tailStep328_valid : TailValid 328 4 tailStep328 := by decide +kernel
private def tailStep332 : TailData := computeTail% 332 4
private theorem tailStep332_valid : TailValid 332 4 tailStep332 := by decide +kernel

def tailPair27 : TailData :=
  tailStep280 +
  tailStep284 +
  tailStep288 +
  tailStep292 +
  tailStep296 +
  tailStep300 +
  tailStep304 +
  tailStep308 +
  tailStep312 +
  tailStep316 +
  tailStep320 +
  tailStep324 +
  tailStep328 +
  tailStep332

theorem tailPanel27 : TailValid 280 56 tailPair27 :=
  (((((((((((((tailStep280_valid.join
    tailStep284_valid).join
    tailStep288_valid).join
    tailStep292_valid).join
    tailStep296_valid).join
    tailStep300_valid).join
    tailStep304_valid).join
    tailStep308_valid).join
    tailStep312_valid).join
    tailStep316_valid).join
    tailStep320_valid).join
    tailStep324_valid).join
    tailStep328_valid).join
    tailStep332_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

