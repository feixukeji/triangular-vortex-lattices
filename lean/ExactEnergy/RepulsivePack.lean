import ExactCertificates.BlockValidation
import SQ.Num.FixSound

/-!
# Packing the 74 signed coordinates of a trial solution

The input column tables have 96-bit entries. A 256-bit radix safely
accommodates each inner product with the fixed-point right-hand side.
All 74 coordinates are recovered from a single integer.
-/

section
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open SQC BlockData Finset

namespace Vortex.Repulsive.Rows.Packing

set_option maxHeartbeats 900000
set_option maxRecDepth 5000

def radix : ℤ := 2^256
def bias : ℤ := 2^255

def horner (d : ℕ → ℤ) : ℕ → ℕ → ℤ
  | _,0 => 0
  | off,n+1 => d off + (horner d (off+1) n <<< 256)

def pack (d : ℕ → ℤ) := horner d 0 74

def digit (v : ℤ) (i : ℕ) : ℤ :=
  (((v + pack (fun _ => bias)) >>> (256*i)) % radix) - bias

lemma horner_eq (d : ℕ → ℤ) (off n : ℕ) :
    horner d off n = ∑ i ∈ range n, d (off+i) * radix^i := by
  induction n generalizing off with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,Int.shiftLeft_eq,ih,sum_range_succ',pow_zero,add_zero,mul_one,
      sum_mul,add_comm (d off)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show off+1+i=off+(i+1) by omega,pow_succ,mul_assoc]
    rfl

lemma pack_eq (d : ℕ → ℤ) : pack d = ∑ i ∈ range 74, d i * radix^i := by
  simp only [pack,horner_eq,zero_add]

lemma digit_aux (n : ℕ) (d : ℕ → ℤ) (h : ∀ j < n, 0 ≤ d j ∧ d j < radix)
    (i : ℕ) (hi : i < n) : ((∑ j ∈ range n, d j * radix^j) / radix^i) % radix = d i := by
  induction n generalizing d i with
  | zero => omega
  | succ n ih =>
    have he : (∑ j ∈ range (n+1), d j * radix^j) =
        d 0 + (∑ j ∈ range n, d (j+1) * radix^j) * radix := by
      rw [sum_range_succ',sum_mul,pow_zero,mul_one,add_comm]
      congr 1
      exact sum_congr rfl fun j _ => by rw [pow_succ,mul_assoc]
    obtain ⟨hl,hu⟩ := h 0 (Nat.succ_pos _)
    rw [he]
    cases i with
    | zero => rw [pow_zero,Int.ediv_one,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hl hu]
    | succ i =>
      rw [pow_succ',← Int.ediv_ediv_of_nonneg (by decide : 0 ≤ radix),
        Int.add_mul_ediv_right _ _ (by decide : radix ≠ 0),
        Int.ediv_eq_zero_of_lt hl hu,zero_add]
      exact ih (fun j => d (j+1)) (fun j hj => h (j+1) (by omega)) i (by omega)

lemma digit_eq (d : ℕ → ℤ) (h : ∀ i < 74, |d i| < bias) (i : ℕ) (hi : i < 74) :
    digit (pack d) i = d i := by
  have he : pack d + pack (fun _ => bias) = pack (fun j => d j + bias) := by
    simp only [pack_eq,add_mul,sum_add_distrib]
  have hb (j : ℕ) (hj : j < 74) : 0 ≤ d j + bias ∧ d j + bias < radix := by
    have h₀ := abs_lt.mp (h j hj)
    have h₁ : radix = bias+bias := by decide
    omega
  rw [digit,he,pack_eq,Int.shiftRight_eq_div_pow,pow_mul,Nat.cast_pow,
    show ((2^256:ℕ):ℤ) = radix by decide,digit_aux 74 _ hb _ hi,add_sub_cancel_right]

def product (plus : Bool) (Y : ℕ → RB) :=
  sumInt (fun m => pack (val (cols plus) m) * (-(Y m).mid)) 74

def dot (plus : Bool) (Y : ℕ → RB) (i : ℕ) :=
  ∑ m ∈ range 74, val (cols plus) m i * (-(Y m).mid)

theorem product_eq (plus : Bool) (Y : ℕ → RB) :
    product plus Y = pack (dot plus Y) := by
  simp only [product,sumInt_eq,pack_eq,dot,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem val_abs (A : Table) (i j : ℕ) : |val A i j| ≤ 2^96 := by
  unfold BlockData.val
  have h := Nat.mod_lt ((A[i]?.getD 0) >>> (96*j)) (by decide : 0 < 2^96)
  rw [abs_le]
  omega

theorem product_digit (plus : Bool) (Y : ℕ → RB) (hY : ∀ j < 74, |(Y j).mid| ≤ 2^140)
    (i : ℕ) (hi : i < 74) : digit (product plus Y) i = dot plus Y i := by
  rw [product_eq]
  apply digit_eq _ _ _ hi
  intro k _
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _ ∈ range 74, (2:ℤ)^96 * 2^140 := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul,abs_neg]
      exact mul_le_mul (val_abs _ _ _) (hY j (mem_range.mp hj)) (abs_nonneg _) (by decide)
    _ < bias := by rw [sum_const,card_range,nsmul_eq_mul]; decide

end Vortex.Repulsive.Rows.Packing
end
