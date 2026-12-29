import ExactCertificates.TaylorModel
import ExactCertificates.Parameter

/-!
# Certified bisection for the compact sign tests

All arithmetic in the executable tests uses the unit 2⁻¹²⁸. Each
subdivision rounds the dyadic midpoint down to an integer grid point.
The tests can discard Taylor coefficients only after an exact proof
that their values vanish.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC
namespace Compact

/-- Evaluate coefficients lo through lo+count−1, shifting lo to degree zero. -/
def evalBox (a : Boxes) (z : RB) (lo : ℕ) : ℕ → RB
  | 0 => RB.zero
  | count+1 => (a lo).add (z.mul (evalBox a z (lo+1) count))

theorem evalBox_mem {a : Boxes} {z : RB} {c : ℕ → ℝ} {y : ℝ} {lo count : ℕ}
    (hz : z.Mem y) (hc : ∀ j < count, (a (lo+j)).Mem (c (lo+j))) :
    (evalBox a z lo count).Mem (∑ j ∈ Finset.range count, c (lo+j) * y^j) := by
  induction count generalizing lo with
  | zero => simpa [evalBox] using RB.mem_zero
  | succ count ih =>
    have hh := ih (lo := lo+1) fun j hj => by
      rw [Nat.add_right_comm]
      exact hc (j+1) (by omega)
    rw [evalBox,Finset.sum_range_succ',pow_zero,mul_one,Nat.add_zero lo,add_comm _ (c lo)]
    have h0 := hc 0 (by omega)
    have eq : (∑ j ∈ Finset.range count, c (lo+(j+1)) * y^(j+1)) =
        y * ∑ j ∈ Finset.range count, c (lo+1+j) * y^j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_right_comm lo 1 j, Nat.add_assoc lo j 1, pow_succ]
      ring
    rw [eq]
    exact RB.mem_add h0 (RB.mem_mul hz hh)

/-- The radius rounds up even when the endpoints have opposite parity. -/
def hull (l r : ℤ) : RB := ⟨(l+r)/2,((r-l+1)/2).toNat⟩

theorem hull_mem {l r : ℤ} {y : ℝ} (hl : (l:ℝ) ≤ y * 2^128) (hr : y * 2^128 ≤ (r:ℝ)) :
    (hull l r).Mem y := by
  have ha : (hull l r).lo ≤ l := by unfold RB.lo hull; dsimp; omega
  have hb : r ≤ (hull l r).hi := by unfold RB.hi hull; dsimp; omega
  have ha' : ((hull l r).lo:ℝ) ≤ l := by exact_mod_cast ha
  have hb' : (r:ℝ) ≤ (hull l r).hi := by exact_mod_cast hb
  unfold RB.lo RB.hi at *
  push_cast at ha' hb'
  rw [RB.Mem,abs_le]
  constructor <;> linarith

def check (a : Boxes) (lo count : ℕ) (l r : ℤ) : ℕ → Bool
  | 0 => (evalBox a (hull l r) lo count).pos
  | depth+1 =>
    (evalBox a (hull l r) lo count).pos ||
      (check a lo count l ((l+r)/2) depth && check a lo count ((l+r)/2) r depth)

theorem check_sound {a : Boxes} {c : ℕ → ℝ} {y : ℝ} {lo count depth : ℕ} {l r : ℤ}
    (hl : (l:ℝ) ≤ y * 2^128) (hr : y * 2^128 ≤ (r:ℝ))
    (hc : ∀ j < count, (a (lo+j)).Mem (c (lo+j))) (h : check a lo count l r depth) :
    0 < ∑ j ∈ Finset.range count, c (lo+j) * y^j := by
  induction depth generalizing l r with
  | zero => exact RB.pos_of_mem (evalBox_mem (hull_mem hl hr) hc) h
  | succ depth ih =>
    rw [check, Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | ⟨ha,hb⟩
    · exact RB.pos_of_mem (evalBox_mem (hull_mem hl hr) hc) h
    rcases le_total (y*2^128) ((((l+r)/2:ℤ)):ℝ) with he|he
    · exact ih hl he ha
    · exact ih he hr hb

variable {x t : ℝ} {m depth : ℕ} {l r : ℤ} {F : ℝ → ℝ} {a : Boxes}

theorem Model.nonneg (ha : Model F x t m a)
    (hl : (l:ℝ) ≤ (t-x) * 2^128) (hr : (t-x) * 2^128 ≤ (r:ℝ))
    (h : check a 0 (m+1) l r depth) : 0 ≤ F t := by
  obtain ⟨_,c,hc,_,_,he⟩ := ha
  rw [he]
  simpa only [Nat.zero_add] using
    (check_sound (c := c) hl hr (fun j hj => hc _ (by omega)) h).le

theorem Model.nonneg_double (ha : Model F x t m a) (hm : 2 ≤ m)
    (h₀ : F x = 0) (h₁ : deriv F x = 0)
    (hl : (l:ℝ) ≤ (t-x) * 2^128) (hr : (t-x) * 2^128 ≤ (r:ℝ))
    (h : check a 2 (m-1) l r depth) : 0 ≤ F t := by
  obtain ⟨_,c,hc,hc₀,hc₁,he⟩ := ha
  have hp := check_sound (c := c) hl hr (fun j hj => hc _ (by omega)) h
  rw [he]
  refine (mul_nonneg (sq_nonneg (t-x)) hp.le).trans_eq ?_
  rw [show m+1 = m-1+1+1 by omega,Finset.sum_range_succ',Finset.sum_range_succ',
    hc₀,hc₁,h₀,h₁,zero_mul,zero_mul,add_zero,add_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show j+1+1 = 2+j by omega,pow_add]
  ring

/-- A common factor t can be cancelled in the first test at the origin. -/
theorem Model.nonneg_linear (ha : Model F x t m a)
    (h₀ : F x = 0) (ht : x ≤ t)
    (hl : (l:ℝ) ≤ (t-x) * 2^128) (hr : (t-x) * 2^128 ≤ (r:ℝ))
    (h : check a 1 m l r depth) : 0 ≤ F t := by
  obtain ⟨_,c,hc,hc₀,_,he⟩ := ha
  have hp := check_sound (c := c) hl hr (fun j hj => hc _ (by omega)) h
  rw [he]
  refine (mul_nonneg (sub_nonneg.mpr ht) hp.le).trans_eq ?_
  rw [Finset.sum_range_succ',hc₀,h₀,zero_mul,add_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm 1 j,pow_succ]
  ring

open Elimination

/-- The nearest node can change inside a panel. Any node used to subtract
the squared margin still gives a valid lower bound on that panel. -/
theorem margin (k : Profile) {n : ℤ} (hn : n ∈ nodes) {z r₀ : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (p : ℕ → ℝ)
    (h₀ : 0 ≤ t*p 0 + r₀)
    (h : ∀ i < degreeBound k, 0 ≤ interiorTest k t r₀ p i)
    (hd : 0 ≤ p (degreeBound k) + r₀) :
    1/10^6 * integerDist nodes t ^ 2 ≤
      average k z (fun i => p i + 1/10^6 * (t-n)^2) + (1+z)/(t+z)*r₀ := by
  have he := pow_le_pow_left₀ (integerDist_nonneg nodes t) (integerDist_le hn t) 2
  rw [sq_abs] at he
  rw [average_add,average_const k hz.le]
  linarith only [he,sign k p ht hz h₀ h hd]

end Compact
end
end TriangularVortexLattices.ExactCertificates
