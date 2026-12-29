module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring

/-!
# Signed integer packing for the band quadrature

Each sample contributes an outer product with 20 rows and 54 columns.
The row polynomial has consecutive powers of the radix and the column
polynomial has powers spaced 20 apart. Their product therefore stores the
whole outer product. We add the same bias to every coefficient **after**
summing, so the input entries may be signed. A single shift and remainder
can then recover any of the 1080 coefficients without a carry.
-/

@[expose] public section

namespace TriangularVortexLattices.ExactCertificates.Packed
open Finset

set_option exponentiation.threshold 320

/-- Horner evaluation with a power-of-two radix and signed entries. -/
def horner (bits : ℕ) (d : ℕ → ℤ) : ℕ → ℕ → ℤ
  | _, 0 => 0
  | off, n+1 => d off + (horner bits d (off+1) n <<< bits)

def packF (d : ℕ → ℤ) := horner 312 d 0 20

def packG (d : ℕ → ℤ) := horner (312*20) d 0 54

/-- A prefix of the sample sum. Prefixes can be split using `packN_add`. -/
def packN : ℕ → (ℕ → ℕ → ℤ) → (ℕ → ℕ → ℤ) → ℤ
  | 0, _, _ => 0
  | n+1, f, g => packN n f g + packF (f n) * packG (g n)

def pack (f g : ℕ → ℕ → ℤ) := packN 1680 f g

def bias : ℤ := 2^311

/-- Every base-2^312 digit of this integer is 2^311. -/
def pad : ℤ :=
  ↑(((((1 : ℕ) <<< (312 * 1080)) - 1) / (2^312 - 1)) <<< 311)

def extract (p : ℤ) (i j : ℕ) : ℕ :=
  ((p + pad).toNat >>> (312 * (i + 20*j))) % 2^312

def get (p : ℤ) (i j : ℕ) : ℤ := (extract p i j : ℤ) - bias

def unbiasedN (n : ℕ) (f g : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  get (packN n f g) i j

def unbiased (f g : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  get (pack f g) i j

theorem packN_eq_sum (n : ℕ) (f g : ℕ → ℕ → ℤ) :
    packN n f g = ∑ s ∈ range n, packF (f s) * packG (g s) := by
  induction n with
  | zero => simp [packN]
  | succ n ih => rw [packN, sum_range_succ, ih]

theorem packN_add (n m : ℕ) (f g : ℕ → ℕ → ℤ) :
    packN (n + m) f g =
      packN n f g + packN m (fun s => f (n + s)) (fun s => g (n + s)) := by
  rw [packN_eq_sum, packN_eq_sum, packN_eq_sum, sum_range_add]

private def poly (r : ℤ) (d : ℕ → ℤ) (n : ℕ) := ∑ k ∈ range n, d k * r^k

private theorem horner_eq (bits : ℕ) (d : ℕ → ℤ) (off n : ℕ) :
    horner bits d off n = poly (2^bits) (fun k => d (off + k)) n := by
  unfold poly
  induction n generalizing off with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, Int.shiftLeft_eq, ih, sum_range_succ', sum_mul, pow_zero,
        mul_one, Nat.add_zero, add_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    dsimp only
    rw [show off + 1 + k = off + (k + 1) by omega, pow_succ, mul_assoc]

private theorem product_eq (r : ℤ) (d e : ℕ → ℤ) (m : ℕ) :
    poly r d 20 * poly (r^20) e m =
      poly r (fun k => d (k%20) * e (k/20)) (20*m) := by
  unfold poly
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ (fun k => e k * (r^20)^k), mul_add, ih, Nat.mul_succ,
        sum_range_add, sum_mul]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    dsimp only
    rw [show (20*m+k)%20 = k by omega, show (20*m+k)/20 = m by omega,
        pow_add, pow_mul]
    ring

private def coeff (n : ℕ) (f g : ℕ → ℕ → ℤ) (k : ℕ) :=
  ∑ s ∈ range n, f s (k%20) * g s (k/20)

private theorem packN_eq_poly (n : ℕ) (f g : ℕ → ℕ → ℤ) :
    packN n f g = poly (2^312) (coeff n f g) 1080 := by
  have he (s : ℕ) :
      packF (f s) * packG (g s) =
        poly (2^312) (fun k => f s (k%20) * g s (k/20)) 1080 := by
    simp only [packF, packG, horner_eq, Nat.zero_add, pow_mul]
    exact product_eq (2^312) (f s) (g s) 54
  rw [packN_eq_sum]
  simp_rw [he, poly, coeff, sum_mul]
  exact sum_comm

private theorem pad_eq_aux (n : ℕ) :
    (↑(((((1 : ℕ) <<< (312 * n)) - 1) / (2^312 - 1)) <<< 311) : ℤ) =
      poly (2^312) (fun _ => bias) n := by
  unfold poly bias
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, pow_mul,
      ← Nat.geomSum_eq (show 2 ≤ (2:ℕ)^312 by decide)]
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem pad_eq : pad = poly (2^312) (fun _ => bias) 1080 :=
  pad_eq_aux 1080

private theorem digit_eq (r : ℕ) (hr : 0 < r) (n : ℕ)
    (d : ℕ → ℕ) (h : ∀ k < n, d k < r) (i : ℕ) (hi : i < n) :
    ((∑ k ∈ range n, d k * r^k) / r^i) % r = d i := by
  induction n generalizing d i with
  | zero => omega
  | succ n ih =>
    have e : ∑ k ∈ range (n+1), d k * r^k =
        d 0 + (∑ k ∈ range n, d (k+1) * r^k) * r := by
      rw [sum_range_succ', sum_mul, pow_zero, mul_one, add_comm]
      congr 1
      exact sum_congr rfl fun _ _ => by rw [pow_succ, mul_assoc]
    have h0 := h 0 (by omega)
    rw [e]
    cases i with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hr,
          Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun k => d (k+1)) (fun k hk => h (k+1) (by omega)) i (by omega)

private theorem coeff_bound (n : ℕ) (f g : ℕ → ℕ → ℤ)
    (hn : n ≤ 1680)
    (hf : ∀ s < n, ∀ k < 20, |f s k| < 2^148)
    (hg : ∀ s < n, ∀ k < 54, |g s k| < 2^148)
    (k : ℕ) (hk : k < 1080) :
    |coeff n f g k| < bias := by
  unfold coeff
  calc
    _ ≤ ∑ s ∈ range n, |f s (k%20) * g s (k/20)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ range n, ((2:ℤ)^148 * 2^148) := by
      refine sum_le_sum fun s hs => ?_
      rw [abs_mul]
      exact mul_le_mul (hf s (mem_range.mp hs) _ (by omega)).le
        (hg s (mem_range.mp hs) _ (by omega)).le (abs_nonneg _) (by decide)
    _ = (n:ℤ) * (2^148 * 2^148) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (1680:ℤ) * (2^148 * 2^148) :=
      mul_le_mul_of_nonneg_right (by omega) (by decide)
    _ < bias := by decide

private theorem get_poly (d : ℕ → ℤ) (hd : ∀ k < 1080, |d k| < bias)
    (i j : ℕ) (hi : i < 20) (hj : j < 54) :
    get (poly (2^312) d 1080) i j = d (i + 20*j) := by
  let a (k : ℕ) := (d k + bias).toNat
  have ha (k : ℕ) (hk : k < 1080) : (a k : ℤ) = d k + bias := by
    exact Int.toNat_of_nonneg (by have h := (abs_lt.mp (hd k hk)).1; omega)
  have hlt (k : ℕ) (hk : k < 1080) : a k < 2^312 := by
    have h := (abs_lt.mp (hd k hk)).2
    have e : (2:ℕ)^312 = (bias+bias).toNat := by decide
    have eq := ha k hk
    rw [e]
    omega
  have he : poly (2^312) d 1080 + pad =
      ((∑ k ∈ range 1080, a k * ((2:ℕ)^312)^k : ℕ) : ℤ) := by
    rw [pad_eq, poly, poly, ← sum_add_distrib, Nat.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.cast_mul, ha k (mem_range.mp hk), Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, add_mul]
  have hk : i + 20*j < 1080 := by omega
  rw [get, extract, he, Int.toNat_natCast, Nat.shiftRight_eq_div_pow, pow_mul,
      digit_eq (2^312) (by decide) 1080 a hlt _ hk, ha _ hk, add_sub_cancel_right]

/-- Decode one coefficient of a previously computed aggregate. -/
theorem get_eq (p : ℤ) (i j n : ℕ) (f g : ℕ → ℕ → ℤ)
    (hp : p = packN n f g) (hn : n ≤ 1680) (hi : i < 20) (hj : j < 54)
    (hf : ∀ s < n, ∀ k < 20, |f s k| < 2^148)
    (hg : ∀ s < n, ∀ k < 54, |g s k| < 2^148) :
    get p i j = ∑ s ∈ range n, f s i * g s j := by
  rw [hp, packN_eq_poly, get_poly _ (coeff_bound n f g hn hf hg) _ _ hi hj,
      coeff, show (i + 20*j)%20 = i by omega, show (i + 20*j)/20 = j by omega]

theorem unbiasedN_eq (n : ℕ) (hn : n ≤ 1680) (f g : ℕ → ℕ → ℤ)
    (hf : ∀ s < n, ∀ k < 20, |f s k| < 2^148)
    (hg : ∀ s < n, ∀ k < 54, |g s k| < 2^148)
    (i j : ℕ) (hi : i < 20) (hj : j < 54) :
    unbiasedN n f g i j = ∑ s ∈ range n, f s i * g s j :=
  get_eq _ i j n f g rfl hn hi hj hf hg

theorem unbiased_eq (f g : ℕ → ℕ → ℤ)
    (hf : ∀ s < 1680, ∀ k < 20, |f s k| < 2^148)
    (hg : ∀ s < 1680, ∀ k < 54, |g s k| < 2^148)
    (i j : ℕ) (hi : i < 20) (hj : j < 54) :
    unbiased f g i j = ∑ s ∈ range 1680, f s i * g s j :=
  unbiasedN_eq 1680 le_rfl f g hf hg i j hi hj

end TriangularVortexLattices.ExactCertificates.Packed
