import ExactCertificates.TailTable
import Lean

/-! Kernel checks for large interpolation nodes on panel 26. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "computeTail% " a:num n:num : term => do
  return toExpr (tailContribution a.getNat n.getNat)
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

private def tailStep224 : TailData := computeTail% 224 4
private theorem tailStep224_valid : TailValid 224 4 tailStep224 := by decide +kernel
private def tailStep228 : TailData := computeTail% 228 4
private theorem tailStep228_valid : TailValid 228 4 tailStep228 := by decide +kernel
private def tailStep232 : TailData := computeTail% 232 4
private theorem tailStep232_valid : TailValid 232 4 tailStep232 := by decide +kernel
private def tailStep236 : TailData := computeTail% 236 4
private theorem tailStep236_valid : TailValid 236 4 tailStep236 := by decide +kernel
private def tailStep240 : TailData := computeTail% 240 4
private theorem tailStep240_valid : TailValid 240 4 tailStep240 := by decide +kernel
private def tailStep244 : TailData := computeTail% 244 4
private theorem tailStep244_valid : TailValid 244 4 tailStep244 := by decide +kernel
private def tailStep248 : TailData := computeTail% 248 4
private theorem tailStep248_valid : TailValid 248 4 tailStep248 := by decide +kernel
private def tailStep252 : TailData := computeTail% 252 4
private theorem tailStep252_valid : TailValid 252 4 tailStep252 := by decide +kernel
private def tailStep256 : TailData := computeTail% 256 4
private theorem tailStep256_valid : TailValid 256 4 tailStep256 := by decide +kernel
private def tailStep260 : TailData := computeTail% 260 4
private theorem tailStep260_valid : TailValid 260 4 tailStep260 := by decide +kernel
private def tailStep264 : TailData := computeTail% 264 4
private theorem tailStep264_valid : TailValid 264 4 tailStep264 := by decide +kernel
private def tailStep268 : TailData := computeTail% 268 4
private theorem tailStep268_valid : TailValid 268 4 tailStep268 := by decide +kernel
private def tailStep272 : TailData := computeTail% 272 4
private theorem tailStep272_valid : TailValid 272 4 tailStep272 := by decide +kernel
private def tailStep276 : TailData := computeTail% 276 4
private theorem tailStep276_valid : TailValid 276 4 tailStep276 := by decide +kernel

def tailPair26 : TailData :=
  tailStep224 +
  tailStep228 +
  tailStep232 +
  tailStep236 +
  tailStep240 +
  tailStep244 +
  tailStep248 +
  tailStep252 +
  tailStep256 +
  tailStep260 +
  tailStep264 +
  tailStep268 +
  tailStep272 +
  tailStep276

theorem tailPanel26 : TailValid 224 56 tailPair26 :=
  (((((((((((((tailStep224_valid.join
    tailStep228_valid).join
    tailStep232_valid).join
    tailStep236_valid).join
    tailStep240_valid).join
    tailStep244_valid).join
    tailStep248_valid).join
    tailStep252_valid).join
    tailStep256_valid).join
    tailStep260_valid).join
    tailStep264_valid).join
    tailStep268_valid).join
    tailStep272_valid).join
    tailStep276_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

