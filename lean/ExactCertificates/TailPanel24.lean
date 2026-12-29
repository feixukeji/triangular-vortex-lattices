import ExactCertificates.TailTable
import Lean

/-! Kernel checks for large interpolation nodes on panel 24. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "computeTail% " a:num n:num : term => do
  return toExpr (tailContribution a.getNat n.getNat)
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

private def tailStep112 : TailData := computeTail% 112 4
private theorem tailStep112_valid : TailValid 112 4 tailStep112 := by decide +kernel
private def tailStep116 : TailData := computeTail% 116 4
private theorem tailStep116_valid : TailValid 116 4 tailStep116 := by decide +kernel
private def tailStep120 : TailData := computeTail% 120 4
private theorem tailStep120_valid : TailValid 120 4 tailStep120 := by decide +kernel
private def tailStep124 : TailData := computeTail% 124 4
private theorem tailStep124_valid : TailValid 124 4 tailStep124 := by decide +kernel
private def tailStep128 : TailData := computeTail% 128 4
private theorem tailStep128_valid : TailValid 128 4 tailStep128 := by decide +kernel
private def tailStep132 : TailData := computeTail% 132 4
private theorem tailStep132_valid : TailValid 132 4 tailStep132 := by decide +kernel
private def tailStep136 : TailData := computeTail% 136 4
private theorem tailStep136_valid : TailValid 136 4 tailStep136 := by decide +kernel
private def tailStep140 : TailData := computeTail% 140 4
private theorem tailStep140_valid : TailValid 140 4 tailStep140 := by decide +kernel
private def tailStep144 : TailData := computeTail% 144 4
private theorem tailStep144_valid : TailValid 144 4 tailStep144 := by decide +kernel
private def tailStep148 : TailData := computeTail% 148 4
private theorem tailStep148_valid : TailValid 148 4 tailStep148 := by decide +kernel
private def tailStep152 : TailData := computeTail% 152 4
private theorem tailStep152_valid : TailValid 152 4 tailStep152 := by decide +kernel
private def tailStep156 : TailData := computeTail% 156 4
private theorem tailStep156_valid : TailValid 156 4 tailStep156 := by decide +kernel
private def tailStep160 : TailData := computeTail% 160 4
private theorem tailStep160_valid : TailValid 160 4 tailStep160 := by decide +kernel
private def tailStep164 : TailData := computeTail% 164 4
private theorem tailStep164_valid : TailValid 164 4 tailStep164 := by decide +kernel

def tailPair24 : TailData :=
  tailStep112 +
  tailStep116 +
  tailStep120 +
  tailStep124 +
  tailStep128 +
  tailStep132 +
  tailStep136 +
  tailStep140 +
  tailStep144 +
  tailStep148 +
  tailStep152 +
  tailStep156 +
  tailStep160 +
  tailStep164

theorem tailPanel24 : TailValid 112 56 tailPair24 :=
  (((((((((((((tailStep112_valid.join
    tailStep116_valid).join
    tailStep120_valid).join
    tailStep124_valid).join
    tailStep128_valid).join
    tailStep132_valid).join
    tailStep136_valid).join
    tailStep140_valid).join
    tailStep144_valid).join
    tailStep148_valid).join
    tailStep152_valid).join
    tailStep156_valid).join
    tailStep160_valid).join
    tailStep164_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

