import ExactCertificates.TailTable
import Lean

/-! Kernel checks for large interpolation nodes on panel 22. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "computeTail% " a:num n:num : term => do
  return toExpr (tailContribution a.getNat n.getNat)
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

private def tailStep0 : TailData := computeTail% 0 4
private theorem tailStep0_valid : TailValid 0 4 tailStep0 := by decide +kernel
private def tailStep4 : TailData := computeTail% 4 4
private theorem tailStep4_valid : TailValid 4 4 tailStep4 := by decide +kernel
private def tailStep8 : TailData := computeTail% 8 4
private theorem tailStep8_valid : TailValid 8 4 tailStep8 := by decide +kernel
private def tailStep12 : TailData := computeTail% 12 4
private theorem tailStep12_valid : TailValid 12 4 tailStep12 := by decide +kernel
private def tailStep16 : TailData := computeTail% 16 4
private theorem tailStep16_valid : TailValid 16 4 tailStep16 := by decide +kernel
private def tailStep20 : TailData := computeTail% 20 4
private theorem tailStep20_valid : TailValid 20 4 tailStep20 := by decide +kernel
private def tailStep24 : TailData := computeTail% 24 4
private theorem tailStep24_valid : TailValid 24 4 tailStep24 := by decide +kernel
private def tailStep28 : TailData := computeTail% 28 4
private theorem tailStep28_valid : TailValid 28 4 tailStep28 := by decide +kernel
private def tailStep32 : TailData := computeTail% 32 4
private theorem tailStep32_valid : TailValid 32 4 tailStep32 := by decide +kernel
private def tailStep36 : TailData := computeTail% 36 4
private theorem tailStep36_valid : TailValid 36 4 tailStep36 := by decide +kernel
private def tailStep40 : TailData := computeTail% 40 4
private theorem tailStep40_valid : TailValid 40 4 tailStep40 := by decide +kernel
private def tailStep44 : TailData := computeTail% 44 4
private theorem tailStep44_valid : TailValid 44 4 tailStep44 := by decide +kernel
private def tailStep48 : TailData := computeTail% 48 4
private theorem tailStep48_valid : TailValid 48 4 tailStep48 := by decide +kernel
private def tailStep52 : TailData := computeTail% 52 4
private theorem tailStep52_valid : TailValid 52 4 tailStep52 := by decide +kernel

def tailPair22 : TailData :=
  tailStep0 +
  tailStep4 +
  tailStep8 +
  tailStep12 +
  tailStep16 +
  tailStep20 +
  tailStep24 +
  tailStep28 +
  tailStep32 +
  tailStep36 +
  tailStep40 +
  tailStep44 +
  tailStep48 +
  tailStep52

theorem tailPanel22 : TailValid 0 56 tailPair22 :=
  (((((((((((((tailStep0_valid.join
    tailStep4_valid).join
    tailStep8_valid).join
    tailStep12_valid).join
    tailStep16_valid).join
    tailStep20_valid).join
    tailStep24_valid).join
    tailStep28_valid).join
    tailStep32_valid).join
    tailStep36_valid).join
    tailStep40_valid).join
    tailStep44_valid).join
    tailStep48_valid).join
    tailStep52_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

