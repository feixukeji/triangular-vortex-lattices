import ExactCertificates.FastSamples
import ExactCertificates.Packed

/-!
# Real parts of packed pointwise products

Separate the uniform contribution from uncertainty in the factors from
the error in shifting a signed dot product by 128 bits. The latter is
charged once for each rounded term and once more for the final shift.
-/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Packed Finset
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

def prodRad : ℕ := (2^120 * 2^32 + 2^136 * 2^9 + 2^9 * 2^32) >>> 128 + 3

def packedB (p : ℤ × ℤ) (n i j : ℕ) : RB :=
  ⟨shr (Packed.get p.1 i j - Packed.get p.2 i j), n * (prodRad + 1) + 1⟩

private theorem size_parts (a : CB) (ha : a.nrm < 2^148) :
    |a.re| < 2^148 ∧ |a.im| < 2^148 := by
  unfold CB.nrm at ha
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  constructor <;> exact_mod_cast (by omega : _ < (2:ℕ)^148)

private theorem sep_bound {a b : CB} (ha : a.nrm < 2^120 ∧ a.rad < 2^9)
    (hb : b.nrm < 2^136 ∧ b.rad < 2^32) :
    (a.mul b).rad ≤ prodRad := by
  have h : a.nrm * b.rad + b.nrm * a.rad + a.rad * b.rad ≤
      2^120 * 2^32 + 2^136 * 2^9 + 2^9 * 2^32 :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha.1.le hb.2.le)
      (Nat.mul_le_mul hb.1.le ha.2.le)) (Nat.mul_le_mul ha.2.le hb.2.le)
  unfold CB.mul prodRad
  simp only [Nat.shiftRight_eq_div_pow]
  exact Nat.add_le_add_right (Nat.div_le_div_right h) _

private theorem real_product {a b : CB} {z w : ℂ} (hz : a.Mem z) (hw : b.Mem w)
    (ha : a.nrm < 2^120 ∧ a.rad < 2^9) (hb : b.nrm < 2^136 ∧ b.rad < 2^32) :
    |(z*w).re * 2^128 - ((a.re*b.re - a.im*b.im : ℤ) : ℝ) / 2^128| ≤
      (prodRad : ℝ) + 1 := by
  have hm := CB.mem_reB (CB.mem_mul hz hw)
  have hr : ((a.mul b).rad : ℝ) ≤ prodRad := by exact_mod_cast sep_bound ha hb
  apply (abs_sub_le _ ((shr (a.re*b.re - a.im*b.im) : ℤ) : ℝ) _).trans
  rw [abs_sub_comm _ (_ / _)]
  exact add_le_add (le_trans hm hr) (abs_shr_sub _)

private theorem sum_product (n : ℕ) (z : ℕ → ℂ) (v : ℕ → ℤ)
    (h : ∀ s < n, |(z s).re * 2^128 - (v s : ℝ) / 2^128| ≤ (prodRad : ℝ) + 1) :
    (RB.mk (shr (∑ s ∈ range n, v s)) (n * (prodRad + 1) + 1)).Mem
      (∑ s ∈ range n, z s).re := by
  rw [RB.mem_iff]
  apply (abs_sub_le _ (((∑ s ∈ range n, v s : ℤ) : ℝ) / 2^128) _).trans
  rw [Nat.cast_add,Nat.cast_one]
  refine add_le_add ?_ (abs_shr_sub _)
  rw [Complex.re_sum,Int.cast_sum,Finset.sum_div,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one] using (Finset.sum_le_sum (s := range n) fun s hs => h s (mem_range.mp hs))

theorem packedB_mem {n i j : ℕ} {p : ℤ × ℤ}
    (W G : ℕ → ℕ → CB) (x y : ℕ → ℕ → ℂ)
    (hw : ∀ s k, (W s k).Mem (x s k)) (hg : ∀ s k, (G s k).Mem (y s k))
    (hp : p = (Packed.packN n (fun s k => (W s k).re) (fun s k => (G s k).re),
               Packed.packN n (fun s k => (W s k).im) (fun s k => (G s k).im)))
    (hn : n ≤ 1680) (hi : i < 20) (hj : j < 54)
    (hb : ∀ s < n, (∀ k < 20, (W s k).nrm < 2^120 ∧ (W s k).rad < 2^9) ∧
      ∀ k < 54, (G s k).nrm < 2^136 ∧ (G s k).rad < 2^32) :
    (packedB p n i j).Mem (∑ s ∈ Finset.range n, x s i * y s j).re := by
  have hf (s : ℕ) (hs : s < n) (k : ℕ) (hk : k < 20) :=
    size_parts (W s k) (lt_trans ((hb s hs).1 k hk).1 (by decide : (2:ℕ)^120 < 2^148))
  have hd (s : ℕ) (hs : s < n) (k : ℕ) (hk : k < 54) :=
    size_parts (G s k) (lt_trans ((hb s hs).2 k hk).1 (by decide : (2:ℕ)^136 < 2^148))
  have hr := Packed.get_eq p.1 i j n (fun s k => (W s k).re) (fun s k => (G s k).re)
    (congrArg Prod.fst hp) hn hi hj (fun s h k l => (hf s h k l).1)
    (fun s h k l => (hd s h k l).1)
  have ht := Packed.get_eq p.2 i j n (fun s k => (W s k).im) (fun s k => (G s k).im)
    (congrArg Prod.snd hp) hn hi hj (fun s h k l => (hf s h k l).2)
    (fun s h k l => (hd s h k l).2)
  rw [packedB,hr,ht,← Finset.sum_sub_distrib]
  exact sum_product n _ _ fun s hs =>
    real_product (hw s i) (hg s j) ((hb s hs).1 i hi) ((hb s hs).2 j hj)

end TriangularVortexLattices.ExactCertificates.Bounds
