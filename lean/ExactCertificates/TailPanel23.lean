import ExactCertificates.TailTable
import Lean

/-! Kernel checks for large interpolation nodes on panel 23. -/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open Lean Elab Term in
local elab "computeTail% " a:num n:num : term => do
  return toExpr (tailContribution a.getNat n.getNat)
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

private def tailStep56 : TailData := computeTail% 56 4
private theorem tailStep56_valid : TailValid 56 4 tailStep56 := by decide +kernel
private def tailStep60 : TailData := computeTail% 60 4
private theorem tailStep60_valid : TailValid 60 4 tailStep60 := by decide +kernel
private def tailStep64 : TailData := computeTail% 64 4
private theorem tailStep64_valid : TailValid 64 4 tailStep64 := by decide +kernel
private def tailStep68 : TailData := computeTail% 68 4
private theorem tailStep68_valid : TailValid 68 4 tailStep68 := by decide +kernel
private def tailStep72 : TailData := computeTail% 72 4
private theorem tailStep72_valid : TailValid 72 4 tailStep72 := by decide +kernel
private def tailStep76 : TailData := computeTail% 76 4
private theorem tailStep76_valid : TailValid 76 4 tailStep76 := by decide +kernel
private def tailStep80 : TailData := computeTail% 80 4
private theorem tailStep80_valid : TailValid 80 4 tailStep80 := by decide +kernel
private def tailStep84 : TailData := computeTail% 84 4
private theorem tailStep84_valid : TailValid 84 4 tailStep84 := by decide +kernel
private def tailStep88 : TailData := computeTail% 88 4
private theorem tailStep88_valid : TailValid 88 4 tailStep88 := by decide +kernel
private def tailStep92 : TailData := computeTail% 92 4
private theorem tailStep92_valid : TailValid 92 4 tailStep92 := by decide +kernel
private def tailStep96 : TailData := computeTail% 96 4
private theorem tailStep96_valid : TailValid 96 4 tailStep96 := by decide +kernel
private def tailStep100 : TailData := computeTail% 100 4
private theorem tailStep100_valid : TailValid 100 4 tailStep100 := by decide +kernel
private def tailStep104 : TailData := computeTail% 104 4
private theorem tailStep104_valid : TailValid 104 4 tailStep104 := by decide +kernel
private def tailStep108 : TailData := computeTail% 108 4
private theorem tailStep108_valid : TailValid 108 4 tailStep108 := by decide +kernel

def tailPair23 : TailData :=
  tailStep56 +
  tailStep60 +
  tailStep64 +
  tailStep68 +
  tailStep72 +
  tailStep76 +
  tailStep80 +
  tailStep84 +
  tailStep88 +
  tailStep92 +
  tailStep96 +
  tailStep100 +
  tailStep104 +
  tailStep108

theorem tailPanel23 : TailValid 56 56 tailPair23 :=
  (((((((((((((tailStep56_valid.join
    tailStep60_valid).join
    tailStep64_valid).join
    tailStep68_valid).join
    tailStep72_valid).join
    tailStep76_valid).join
    tailStep80_valid).join
    tailStep84_valid).join
    tailStep88_valid).join
    tailStep92_valid).join
    tailStep96_valid).join
    tailStep100_valid).join
    tailStep104_valid).join
    tailStep108_valid)

end TriangularVortexLattices.ExactCertificates.Bounds

