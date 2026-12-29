import ExactCertificates.HarmonicProduct

/-!
# Reusable products of the periodic columns

Three integers encode all twenty columns through the order of one panel.
The temporary array used to compute the candidates has no logical role.
The checks compare all three integers and the required size guards with
the original expressions before any coefficient can be used.
-/
namespace TriangularVortexLattices.ExactCertificates.Compact.Harmonics
open SQC Bounds Pole Spectrum Finset Set PackedRows

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

abbrev Packet := ℤ × ℤ × ℤ

def combine (X Y : Table) : Packet :=
  (product mid mid X Y,product (fun a => |mid a|) rad X Y,product rad mag X Y)

def retained (X : Table) (n : ℕ) : Table :=
  let t := (Array.range n).map fun j => (Array.range 78).map (X j)
  fun j l => (t[j]?.getD #[])[l]?.getD RB.zero

def propose (d : Bool) (i : Panel) : Packet :=
  combine (retained leftTable 20) (retained (rightTable d i) 54)

def Matches (p : Packet) (d : Bool) (i : Panel) : Prop :=
  p = combine leftTable (rightTable d i) ∧ ∀ k : Fin 54, regular (rightTable d i k.val)

instance (p : Packet) (d : Bool) (i : Panel) : Decidable (Matches p d i) := by
  unfold Matches
  infer_instance

private theorem regular_left : ∀ a : Fin 20, regular (leftTable a.val) := by decide +kernel

def unpack (p : Packet) (a k : ℕ) : RB :=
  (recover (Packed.get p.1 a k)
    (Packed.get p.2.1 a k + Packed.get p.2.2 a k)).mulInt k.factorial

def usePacket (p : Packet) (d : Bool) (i : Panel) (a : Fin 20) : Boxes :=
  taylorBoxes (order i) (fun k => if k < 54 then unpack p a.val k else approx d i a.val k)
    (if d then decayLimit 10 264 62 (order i) (leftB i)
     else decayLimit 4 120 62 (order i) (leftB i))

theorem Matches.eq {p : Packet} {d : Bool} {i : Panel} (h : Matches p d i) (a : Fin 20) :
    usePacket p d i a = packedBoxes d i a := by
  have he : (fun k => if k < 54 then unpack p a.val k else approx d i a.val k) =
      approx d i a.val := by
    funext k
    split
    next hk =>
      rw [h.1,approx,block]
      simp only [regular_left a,show regular (rightTable d i k) = true from h.2 ⟨k,hk⟩,
        Bool.and_true,ite_true]
      rfl
    rfl
  rw [usePacket,he,packedBoxes]

abbrev AllPackets := Bool → Panel → Packet

def fromPackets (P : AllPackets) (d : Bool) (j : Order) (n : ℤ) (i : Panel) : Boxes :=
  let a := position j n
  if h : a < 20 ∧ j = poleOrder a ∧ n = listedNode a then usePacket (P d i) d i ⟨a,h.1⟩
  else harmonicBoxes d j n i

theorem fromPackets_eq {P : AllPackets} (h : ∀ d i, Matches (P d i) d i) :
    fromPackets P = boxes := by
  funext d j n i
  simp only [fromPackets,boxes,(h d i).eq]

end TriangularVortexLattices.ExactCertificates.Compact.Harmonics
