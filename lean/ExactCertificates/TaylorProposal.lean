import ExactCertificates.TaylorPackets
import ExactCertificates.HarmonicPacket
import ExactCertificates.SeedValues

/-!
# Candidate factors for the Taylor products

The producer evaluates the radial recurrences with arrays. The proofs
checking the output refer to the original definitions on natural indices.
Consequently no property of these temporary arrays is needed.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC PackedRows Finset Pole Bounds
namespace Compact.Fast.Packets

abbrev Raw := List (List Entry)

def read (v : Raw) : Batch := fun a k => ((v[a]?.getD [])[k]?).getD default

private def directSeries (i : Panel) (n : ℤ) (f : Array RB) (m : ℕ) : Array RB :=
  let v := iterArr RB.zero (Radial.directStep (center8 i - 8*n) (aget f)) (m + 1)
  (Array.range (m+1)).map fun k => aget v (k+1)

private def dualSeries (i : Panel) (n : ℤ) (f : Array RB) (w : Boxes) (m : ℕ) : Array RB :=
  let v := iterArr (Radial.Triple.mk RB.zero (w 0) (w 1)) (Radial.step i n (aget f)) m
  v.map Radial.Triple.curr

private def zeroSeries (d : Bool) (i : Panel) : Array RB :=
  let v := (Array.range 16).map (fun l => harmonicCoeffB .double 0 (Fin.ofNat 16 l))
  let series := fun k => (sumC (fun l : Fin 16 =>
    (aget v l.val).mul (harmonicWaveB d k i l))).reB
  (Array.range (order i+1)).map (taylorBoxes (order i) series
    (if d then decayLimit 10 264 62 (order i) (leftB i)
    else decayLimit 4 120 62 (order i) (leftB i)))

private def halfColumns (B : Basis) (i : Panel) (d : Bool) : Array (Array RB) :=
  let m := order i
  let degrees := Array.range (m+1)
  let g := (Array.range (m+4)).map (fun k => backgroundB d k (centerB i))
  let back := taylorBoxes m (aget g) (if d then decayLimit 14 816 69 m (leftB i) else directLimit 240 m)
  let limit := if d then decayLimit 14 408 69 m (leftB i) else directLimit 120 m
  let pole := fun (n : ℤ) (j : Order) =>
    let first := if d then dualSeries i n g (B.seed .simple n i) (m+1)
      else directSeries i n g (m+1)
    let v := if j = .simple then first else
      if d then dualSeries i n first (B.seed .double n i) m else directSeries i n first m
    degrees.map (taylorBoxes m (aget v) limit)
  (Array.range 78).map fun l => match l with
    | 0 => degrees.map back
    | 1 => zeroSeries d i
    | 2 => pole 0 .double
    | 3 => pole 0 .simple
    | k+4 =>
      let j := Interpolation.order (listedSlope k)
      let n := listedNode k
      if k < 20 then degrees.map (B.harmonic d j n i) else pole n j

def sampleY (B : Basis) (s : ℤ) (i : Panel) : Array (Array RB) :=
  let u := halfColumns B i false
  let v := halfColumns B i true
  (Array.range 78).map fun k =>
    let f := aget u k
    let g := aget v k
    (Array.range (order i+1)).map fun d => (aget f d).add ((RB.ofInt s).mul (aget g d))

def sampleX (T : Solutions) : Array (Array RB) :=
  (Array.range 108).map fun j => (Array.range 78).map (T.row j)

def proposeY (B : Basis) (s : ℤ) (i : Panel) : Raw :=
  let data := sampleY B s i
  (List.range 3).map fun a =>
    (List.range 78).map (jets (fun d k => (aget data k)[20*a+d]?.getD RB.zero))

def proposeX (T : Solutions) : Raw :=
  let data := sampleX T
  (List.range 2).map fun a =>
    (List.range 78).map (coeffs (fun j k => aget (aget data (54*a+j)) k))

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
