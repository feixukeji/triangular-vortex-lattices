import ExactCertificates.Packed
import SQ.Num.FixSound

/-!
# A simultaneous enclosure for 1080 real scalar products

The inner dimension is 78, accounting for the four free columns and the
74 columns of the finite interpolation problem. We round input balls to
units of 2⁻⁸⁰ and form three packed products. Their digits contain the
signed centers and two nonnegative contributions to the radii. Oversized
inputs are masked out of the packed products. Affected entries are
computed directly at the original precision.
-/
namespace TriangularVortexLattices.ExactCertificates.PackedRows
open SQC Finset

set_option maxRecDepth 5000
set_option maxHeartbeats 900000

def mid (a : RB) : ℤ := a.mid / 2^48
def rad (a : RB) : ℤ := (a.rad : ℤ) / 2^48 + 2
def mag (a : RB) : ℤ := |mid a| + rad a

def fits (a : RB) : Bool := decide (mag a < 2^148)
def mask (f : RB → ℤ) (a : RB) := if fits a then f a else 0
def regular (X : ℕ → RB) := allUpto (fun k => fits (X k)) 78

abbrev Table := ℕ → ℕ → RB

def product (f g : RB → ℤ) (X Y : Table) : ℤ :=
  Packed.packN 78 (fun k i => mask f (X i k)) (fun k j => mask g (Y j k))

def recover (m r : ℤ) : RB := ⟨m / 2^32, (r / 2^32).toNat + 2⟩

def block (X Y : Table) (i j : ℕ) : RB :=
  if regular (X i) && regular (Y j) then
    recover (Packed.get (product mid mid X Y) i j)
      (Packed.get (product (fun a => |mid a|) rad X Y) i j +
       Packed.get (product rad mag X Y) i j)
  else sumRB (fun k => (X i k).mul (Y j k)) 78

theorem rad_nonneg (a : RB) : 0 ≤ rad a := by
  unfold rad
  omega

theorem shorten {a : RB} {x : ℝ} (hx : a.Mem x) :
    |x * 2^80 - (mid a : ℝ)| ≤ (rad a : ℝ) := by
  have hm := ediv_bounds a.mid (2^48) (by decide)
  have hr := ediv_bounds a.rad (2^48) (by decide)
  simp only [Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] at hm hr
  rw [RB.mem_iff,abs_le] at hx
  rw [abs_le,mid,rad,Int.cast_add,Int.cast_ofNat]
  constructor <;> linarith only [hm.1,hm.2,hr.2,hx.1,hx.2]

theorem shortened_bound {a : RB} {x : ℝ} (hx : a.Mem x) :
    |x * 2^80| ≤ (mag a : ℝ) := by
  rw [mag,Int.cast_add,Int.cast_abs,add_comm]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (shorten hx))

def err (a b : RB) : ℤ := |mid a| * rad b + rad a * mag b

theorem prod_bound {a b : RB} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    |x*y*2^160 - ((mid a * mid b : ℤ) : ℝ)| ≤ (err a b : ℝ) := by
  rw [Int.cast_mul,err,Int.cast_add,Int.cast_mul,Int.cast_abs,Int.cast_mul,
    show x*y*2^160 - (mid a:ℝ)*mid b =
      (mid a:ℝ)*(y*2^80-mid b) + (x*2^80-mid a)*(y*2^80) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (shorten hy) (abs_nonneg _))
    (mul_le_mul (shorten hx) (shortened_bound hy) (abs_nonneg _)
      (by exact_mod_cast rad_nonneg a))

theorem recover_mem {m r : ℤ} {z : ℝ} (hz : |z * 2^160 - (m : ℝ)| ≤ (r : ℝ)) :
    (recover m r).Mem z := by
  have hm := ediv_bounds m (2^32) (by decide)
  have hr := ediv_bounds r (2^32) (by decide)
  simp only [Int.cast_pow,Int.cast_ofNat] at hm hr
  have he : ((r / 2^32 : ℤ) : ℝ) ≤ ((r / 2^32 : ℤ).toNat : ℝ) := by
    exact_mod_cast (show (r / 2^32 : ℤ) ≤ ((r / 2^32 : ℤ).toNat : ℤ) by omega)
  rw [abs_le] at hz
  rw [RB.mem_iff,recover,abs_le]
  simp only [Nat.cast_add,Nat.cast_ofNat]
  constructor <;> linarith only [hz.1,hz.2,hm.1,hm.2,hr.2,he]

def Dominated (f : RB → ℤ) := ∀ a, |f a| ≤ mag a

theorem dom_mid : Dominated mid := fun a => le_add_of_nonneg_right (rad_nonneg a)
theorem dom_abs : Dominated (fun a => |mid a|) :=
  fun a => by rw [abs_abs]; exact dom_mid a
theorem dom_rad : Dominated rad := by
  intro a
  rw [abs_of_nonneg (rad_nonneg a)]
  exact le_add_of_nonneg_left (abs_nonneg _)
theorem dom_mag : Dominated mag := by
  intro a
  exact le_of_eq (abs_of_nonneg (add_nonneg (abs_nonneg _) (rad_nonneg a)))

theorem masked_lt {f : RB → ℤ} (h : Dominated f) (a : RB) : |mask f a| < 2^148 := by
  unfold mask
  split
  · rename_i ha
    exact lt_of_le_of_lt (h a) (of_decide_eq_true ha)
  · decide

theorem product_eq {X Y : Table} {i j : ℕ} (hi : i < 20) (hj : j < 54)
    (hu : regular (X i)) (hv : regular (Y j)) {f g : RB → ℤ}
    (hf : Dominated f) (hg : Dominated g) :
    Packed.get (product f g X Y) i j = ∑ k ∈ range 78, f (X i k) * g (Y j k) := by
  rw [product, Packed.get_eq _ i j 78 (fun k i => mask f (X i k)) (fun k j => mask g (Y j k))
    rfl (by decide) hi hj (fun _ _ _ _ => masked_lt hf _) (fun _ _ _ _ => masked_lt hg _)]
  exact sum_congr rfl fun k hk => by
    simp only [mask,allUpto_spec hu k (mem_range.mp hk),
      allUpto_spec hv k (mem_range.mp hk),ite_true]

theorem block_mem {X Y : Table} {i j : ℕ} (hi : i < 20) (hj : j < 54)
    {x y : ℕ → ℝ} (hx : ∀ k < 78, (X i k).Mem (x k))
    (hy : ∀ k < 78, (Y j k).Mem (y k)) :
    (block X Y i j).Mem (∑ k ∈ Finset.range 78, x k * y k) := by
  unfold block
  split
  · rename_i h
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp h
    rw [product_eq hi hj hu hv dom_mid dom_mid, product_eq hi hj hu hv dom_abs dom_rad,
      product_eq hi hj hu hv dom_rad dom_mag, ← sum_add_distrib]
    apply recover_mem
    rw [Int.cast_sum,Int.cast_sum,sum_mul,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum (fun k hk => prod_bound (hx k (mem_range.mp hk)) (hy k (mem_range.mp hk)))
  exact mem_sumRB fun k hk => RB.mem_mul (hx k hk) (hy k hk)

end TriangularVortexLattices.ExactCertificates.PackedRows

