import ExactCertificates.Indexing

/-!
# Checked core of both analytic matrices

Each row proof evaluates all twenty periodic columns for both signs and
both coordinates. The bounds hold at the 10⁻¹⁶ scale, considerably finer
than the precision needed for the inverse norm.
-/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open BlockData Interpolation
set_option maxHeartbeats 10000000
set_option maxRecDepth 18000

private theorem row0 : goodCore 0 := by decide +kernel
private theorem row1 : goodCore 1 := by decide +kernel
private theorem row2 : goodCore 2 := by decide +kernel
private theorem row3 : goodCore 3 := by decide +kernel
private theorem row4 : goodCore 4 := by decide +kernel
private theorem row5 : goodCore 5 := by decide +kernel
private theorem row6 : goodCore 6 := by decide +kernel
private theorem row7 : goodCore 7 := by decide +kernel
private theorem row8 : goodCore 8 := by decide +kernel
private theorem row9 : goodCore 9 := by decide +kernel
private theorem row10 : goodCore 10 := by decide +kernel
private theorem row11 : goodCore 11 := by decide +kernel
private theorem row12 : goodCore 12 := by decide +kernel
private theorem row13 : goodCore 13 := by decide +kernel
private theorem row14 : goodCore 14 := by decide +kernel
private theorem row15 : goodCore 15 := by decide +kernel
private theorem row16 : goodCore 16 := by decide +kernel
private theorem row17 : goodCore 17 := by decide +kernel
private theorem row18 : goodCore 18 := by decide +kernel
private theorem row19 : goodCore 19 := by decide +kernel
private theorem row20 : goodCore 20 := by decide +kernel
private theorem row21 : goodCore 21 := by decide +kernel
private theorem row22 : goodCore 22 := by decide +kernel
private theorem row23 : goodCore 23 := by decide +kernel
private theorem row24 : goodCore 24 := by decide +kernel
private theorem row25 : goodCore 25 := by decide +kernel
private theorem row26 : goodCore 26 := by decide +kernel
private theorem row27 : goodCore 27 := by decide +kernel
private theorem row28 : goodCore 28 := by decide +kernel
private theorem row29 : goodCore 29 := by decide +kernel
private theorem row30 : goodCore 30 := by decide +kernel
private theorem row31 : goodCore 31 := by decide +kernel
private theorem row32 : goodCore 32 := by decide +kernel
private theorem row33 : goodCore 33 := by decide +kernel
private theorem row34 : goodCore 34 := by decide +kernel
private theorem row35 : goodCore 35 := by decide +kernel
private theorem row36 : goodCore 36 := by decide +kernel
private theorem allCore (k : Fin 37) : goodCore k.val := by
  fin_cases k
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
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36

theorem listed_core (i j : Fin 74) (hj : j.val < 20) (plus : Bool) :
    listedGood i.val j.val plus := by
  have h := allCore ⟨i.val / 2, by omega⟩ ⟨i.val%2,by omega⟩ ⟨j.val,hj⟩ plus
  simpa only [Nat.div_add_mod] using h

theorem core_enclosure (plus : Bool) (i j : FinIndex) (hj : j.1.val ∈ coreNodes) :
    |entry (if plus then 1 else -1) i j - center (centralRows plus) i j| ≤ 1/10^16 := by
  rw [(serial_correct j).1] at hj
  have h := listed_core (serial i) (serial j) ((listed_core_iff _).mp hj) plus
  unfold listedGood at h
  rw [← (serial_correct i).1,← (serial_correct j).1,
    ← (serial_correct i).2,← (serial_correct j).2] at h
  have hb := within_sound (by decide : 0 < 10^16) (entry_mem plus i j) h
  simpa only [Nat.cast_pow, Nat.cast_ofNat, center] using hb

end TriangularVortexLattices.ExactCertificates.Bounds
