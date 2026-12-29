import ExactCertificates.TailTable
import Lean

/-! Kernel checks for large interpolation nodes on panel 25. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "computeTail% " a:num n:num : term => do
  return toExpr (tailContribution a.getNat n.getNat)
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

private def tailStep168 : TailData := computeTail% 168 4
private theorem tailStep168_valid : TailValid 168 4 tailStep168 := by decide +kernel
private def tailStep172 : TailData := computeTail% 172 4
private theorem tailStep172_valid : TailValid 172 4 tailStep172 := by decide +kernel
private def tailStep176 : TailData := computeTail% 176 4
private theorem tailStep176_valid : TailValid 176 4 tailStep176 := by decide +kernel
private def tailStep180 : TailData := computeTail% 180 4
private theorem tailStep180_valid : TailValid 180 4 tailStep180 := by decide +kernel
private def tailStep184 : TailData := computeTail% 184 4
private theorem tailStep184_valid : TailValid 184 4 tailStep184 := by decide +kernel
private def tailStep188 : TailData := computeTail% 188 4
private theorem tailStep188_valid : TailValid 188 4 tailStep188 := by decide +kernel
private def tailStep192 : TailData := computeTail% 192 4
private theorem tailStep192_valid : TailValid 192 4 tailStep192 := by decide +kernel
private def tailStep196 : TailData := computeTail% 196 4
private theorem tailStep196_valid : TailValid 196 4 tailStep196 := by decide +kernel
private def tailStep200 : TailData := computeTail% 200 4
private theorem tailStep200_valid : TailValid 200 4 tailStep200 := by decide +kernel
private def tailStep204 : TailData := computeTail% 204 4
private theorem tailStep204_valid : TailValid 204 4 tailStep204 := by decide +kernel
private def tailStep208 : TailData := computeTail% 208 4
private theorem tailStep208_valid : TailValid 208 4 tailStep208 := by decide +kernel
private def tailStep212 : TailData := computeTail% 212 4
private theorem tailStep212_valid : TailValid 212 4 tailStep212 := by decide +kernel
private def tailStep216 : TailData := computeTail% 216 4
private theorem tailStep216_valid : TailValid 216 4 tailStep216 := by decide +kernel
private def tailStep220 : TailData := computeTail% 220 4
private theorem tailStep220_valid : TailValid 220 4 tailStep220 := by decide +kernel

def tailPair25 : TailData :=
  tailStep168 +
  tailStep172 +
  tailStep176 +
  tailStep180 +
  tailStep184 +
  tailStep188 +
  tailStep192 +
  tailStep196 +
  tailStep200 +
  tailStep204 +
  tailStep208 +
  tailStep212 +
  tailStep216 +
  tailStep220

theorem tailPanel25 : TailValid 168 56 tailPair25 :=
  (((((((((((((tailStep168_valid.join
    tailStep172_valid).join
    tailStep176_valid).join
    tailStep180_valid).join
    tailStep184_valid).join
    tailStep188_valid).join
    tailStep192_valid).join
    tailStep196_valid).join
    tailStep200_valid).join
    tailStep204_valid).join
    tailStep208_valid).join
    tailStep212_valid).join
    tailStep216_valid).join
    tailStep220_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

