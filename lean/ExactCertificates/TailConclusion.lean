import ExactCertificates.TailPanel22
import ExactCertificates.TailPanel23
import ExactCertificates.TailPanel24
import ExactCertificates.TailPanel25
import ExactCertificates.TailPanel26
import ExactCertificates.TailPanel27
import ExactCertificates.TailPanel28
import ExactCertificates.TailPanel29
import ExactCertificates.TailBridge

/-!
# Checked enclosures for the thirty remaining noncore rows

The real and imaginary products for all eight panels are added before
decoding. Each row check covers every noncore column and both signs.
-/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open Interpolation BlockData
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

def tailData : TailData :=
  tailPair22 + tailPair23 + tailPair24 + tailPair25 + tailPair26 + tailPair27 + tailPair28 + tailPair29

theorem tailData_valid : TailValid 0 448 tailData :=
  (((((((tailPanel22.join
    tailPanel23).join
    tailPanel24).join
    tailPanel25).join
    tailPanel26).join
    tailPanel27).join
    tailPanel28).join
    tailPanel29)

private theorem row0 : tailGood tailData 0 := by decide +kernel
private theorem row1 : tailGood tailData 1 := by decide +kernel
private theorem row2 : tailGood tailData 2 := by decide +kernel
private theorem row3 : tailGood tailData 3 := by decide +kernel
private theorem row4 : tailGood tailData 4 := by decide +kernel
private theorem row5 : tailGood tailData 5 := by decide +kernel
private theorem row6 : tailGood tailData 6 := by decide +kernel
private theorem row7 : tailGood tailData 7 := by decide +kernel
private theorem row8 : tailGood tailData 8 := by decide +kernel
private theorem row9 : tailGood tailData 9 := by decide +kernel
private theorem row10 : tailGood tailData 10 := by decide +kernel
private theorem row11 : tailGood tailData 11 := by decide +kernel
private theorem row12 : tailGood tailData 12 := by decide +kernel
private theorem row13 : tailGood tailData 13 := by decide +kernel
private theorem row14 : tailGood tailData 14 := by decide +kernel
private theorem row15 : tailGood tailData 15 := by decide +kernel
private theorem row16 : tailGood tailData 16 := by decide +kernel
private theorem row17 : tailGood tailData 17 := by decide +kernel
private theorem row18 : tailGood tailData 18 := by decide +kernel
private theorem row19 : tailGood tailData 19 := by decide +kernel
private theorem row20 : tailGood tailData 20 := by decide +kernel
private theorem row21 : tailGood tailData 21 := by decide +kernel
private theorem row22 : tailGood tailData 22 := by decide +kernel
private theorem row23 : tailGood tailData 23 := by decide +kernel
private theorem row24 : tailGood tailData 24 := by decide +kernel
private theorem row25 : tailGood tailData 25 := by decide +kernel
private theorem row26 : tailGood tailData 26 := by decide +kernel
private theorem row27 : tailGood tailData 27 := by decide +kernel
private theorem row28 : tailGood tailData 28 := by decide +kernel
private theorem row29 : tailGood tailData 29 := by decide +kernel

private theorem rows : ∀ i : Fin 30, tailGood tailData i.val := by
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29

theorem tail_enclosure15 (plus : Bool) (i j : FinIndex)
    (h₀ : 25 ≤ i.1.val) (h₁ : i.1.val < 61) (hj : j.1.val ∉ coreNodes) :
    |entry (if plus then 1 else -1) i j - center (centralRows plus) i j| ≤ 1/10^15 :=
  tail_enclosure_of_checks tailData_valid rows plus i j h₀ h₁ hj

end TriangularVortexLattices.ExactCertificates.Bounds

