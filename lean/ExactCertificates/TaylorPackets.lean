import ExactCertificates.TaylorDot

/-!
# Reusing the two factors in the packed Taylor products

A packet holds three signed integers per coordinate. One factor depends
only on the sign and Taylor panel. The other depends only on the solution
table. Transposition places the Taylor coefficients in the dense factor.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC PackedRows Finset
namespace Compact.Fast.Packets
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

abbrev Entry := ℤ × ℤ × ℤ
abbrev Packet := ℕ → Entry
abbrev Batch := ℕ → Packet

def coeffs (X : Table) (k : ℕ) : Entry :=
  (Packed.packG (fun j => mask mid (X j k)),
   Packed.packG (fun j => mask (fun a => |mid a|) (X j k)),
   Packed.packG (fun j => mask rad (X j k)))

def jets (Y : Table) (k : ℕ) : Entry :=
  (Packed.packF (fun d => mask mid (Y d k)),
   Packed.packF (fun d => mask rad (Y d k)),
   Packed.packF (fun d => mask mag (Y d k)))

def ValidX (p : Packet) (X : Table) : Prop :=
  (∀ k : Fin 78, p k.val = coeffs X k.val) ∧ (∀ j : Fin 54, regular (X j.val))

def ValidY (p : Packet) (Y : Table) : Prop :=
  (∀ k : Fin 78, p k.val = jets Y k.val) ∧ (∀ d : Fin 20, regular (Y d.val))

instance (p : Packet) (X : Table) : Decidable (ValidX p X) := by unfold ValidX; infer_instance
instance (p : Packet) (Y : Table) : Decidable (ValidY p Y) := by unfold ValidY; infer_instance

def combine (p q : Packet) (f : Entry → ℤ) : ℤ := sumInt (fun k => f (q k) * f (p k)) 78

def recoverAt (p q : Packet) (j d : ℕ) : RB :=
  recover (Packed.get (combine p q Prod.fst) d j)
    (Packed.get (combine p q (fun x => x.2.1)) d j +
     Packed.get (combine p q (fun x => x.2.2)) d j)

variable {p q : Packet} {X Y : Table} {d j : ℕ}

theorem inspect (hp : ValidX p X) (hq : ValidY q Y) (hj : j < 54) (hd : d < 20)
    (f : Entry → ℤ) {g h : RB → ℤ} (hg : Dominated g) (hh : Dominated h)
    (ep : ∀ k, f (coeffs X k) = Packed.packG (fun u => mask g (X u k)))
    (eq : ∀ k, f (jets Y k) = Packed.packF (fun v => mask h (Y v k))) :
    Packed.get (combine p q f) d j = ∑ k ∈ range 78, g (X j k) * h (Y d k) := by
  have ha : combine p q f =
      Packed.packN 78 (fun k v => mask h (Y v k)) (fun k u => mask g (X u k)) := by
    rw [combine,sumInt_eq,Packed.packN_eq_sum]
    refine sum_congr rfl fun k hk => ?_
    have xp : p k = coeffs X k := hp.1 ⟨k,mem_range.mp hk⟩
    have yq : q k = jets Y k := hq.1 ⟨k,mem_range.mp hk⟩
    rw [xp,yq,ep,eq]
  rw [ha,show Packed.packN 78 (fun k v => mask h (Y v k)) (fun k u => mask g (X u k)) =
    product h g Y X by rfl,product_eq hd hj (hq.2 ⟨d,hd⟩) (hp.2 ⟨j,hj⟩) hh hg]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem recoverAt_eq (hp : ValidX p X) (hq : ValidY q Y) (hj : j < 54) (hd : d < 20) :
    recoverAt p q j d =
      recover (∑ k ∈ range 78, mid (X j k) * mid (Y d k))
        ((∑ k ∈ range 78, |mid (X j k)| * rad (Y d k)) +
         ∑ k ∈ range 78, rad (X j k) * mag (Y d k)) := by
  rw [recoverAt,
    inspect hp hq hj hd _ dom_mid dom_mid (fun _ => rfl) (fun _ => rfl),
    inspect hp hq hj hd _ dom_abs dom_rad (fun _ => rfl) (fun _ => rfl),
    inspect hp hq hj hd _ dom_rad dom_mag (fun _ => rfl) (fun _ => rfl)]

def xTable (T : Solutions) (a : ℕ) : Table := fun j => T.row (54*a+j)
def yTable (B : Basis) (s : ℤ) (i : Panel) (a : ℕ) : Table :=
  fun d k => if 20*a+d ≤ order i then B.columnB (RB.ofInt s) i k (20*a+d) else RB.zero

def ValidRows (P : Batch) (T : Solutions) := ∀ a : Fin 2, ValidX (P a.val) (xTable T a.val)

def ValidJets (Q : Batch) (B : Basis) (s : ℤ) (i : Panel) :=
  ∀ a : Fin 3, ValidY (Q a.val) (yTable B s i a.val)

instance (P : Batch) (T : Solutions) : Decidable (ValidRows P T) := by
  unfold ValidRows; infer_instance

instance (Q : Batch) (B : Basis) (s : ℤ) (i : Panel) : Decidable (ValidJets Q B s i) := by
  unfold ValidJets; infer_instance

def packed (P Q : Batch) (j d : ℕ) : RB :=
  recoverAt (P (j/54)) (Q (d/20)) (j%54) (d%20)

theorem packed_eq {P Q : Batch} {T : Solutions} {B : Basis} {s : ℤ} {i : Panel}
    (hp : ValidRows P T) (hq : ValidJets Q B s i) (hj : j < 108) (hd : d < 54) :
    packed P Q j d = synthesize B T s i j d := by
  have hj' := Nat.mod_lt j (by decide : 0 < 54)
  have hd' := Nat.mod_lt d (by decide : 0 < 20)
  have ha : ValidX (P (j/54)) (xTable T (j/54)) := hp ⟨j/54,by omega⟩
  have hb : ValidY (Q (d/20)) (yTable B s i (d/20)) := hq ⟨d/20,by omega⟩
  have hx : regular (xTable T (j/54) (j%54)) := ha.2 ⟨_,hj'⟩
  have hy : regular (yTable B s i (d/20) (d%20)) := hb.2 ⟨_,hd'⟩
  let X : Table := fun k => T.row (j/20*20+k)
  let Y : Table := fun u l => if u ≤ order i then B.columnB (RB.ofInt s) i l u else RB.zero
  have rx : regular (X (j%20)) := by
    simpa only [X,xTable,Nat.div_add_mod,show j/20*20+j%20=j by omega] using hx
  have ry : regular (Y d) := by
    unfold yTable at hy
    simpa only [Y,Nat.div_add_mod] using hy
  change packed P Q j d = block X Y (j%20) d
  have hj'' := Nat.mod_lt j (by decide : 0 < 20)
  rw [packed,recoverAt_eq ha hb hj' hd',block,ite_eq_left (by simp [rx,ry]),
    product_eq hj'' hd rx ry dom_mid dom_mid,
    product_eq hj'' hd rx ry dom_abs dom_rad,
    product_eq hj'' hd rx ry dom_rad dom_mag]
  simp only [X,Y,xTable,yTable,Nat.div_add_mod,show j/20*20+j%20=j by omega]

end Compact.Fast.Packets
end
end TriangularVortexLattices.ExactCertificates
