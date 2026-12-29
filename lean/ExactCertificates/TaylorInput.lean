import ExactCertificates.TaylorWeights

/-!
# Executable inputs of the compact checks

The polynomial rows and cone decimals determine every constant and
free coefficient. The two scaled amplitudes are enclosed from the
single ball for the scale parameter.
-/

namespace TriangularVortexLattices.ExactCertificates
section
open SQC Bounds Elimination Vortex.Repulsive
namespace Compact
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000

def constantB (k : Profile) (i : ℕ) : RB :=
  match k with
  | .plus => ((((RB.ofFrac 73 400).add ((RB.ofFrac 17 250).mul (cubicB k 1 i))).add
      ((RB.ofFrac 3 125).mul (cubicB k 2 i))).add
      ((RB.ofFrac 3 250).mul (cubicB k 3 i))).neg
  | .minus => RB.zero
  | .upper => RB.ofFrac 1 4
  | .lower => RB.ofFrac 1 20

def decimalB (k : Profile) (j i : ℕ) : RB :=
  let table := if k = .plus then plusTable else minusTable
  RB.ofFrac ((((table[j]?).getD [])[i]?).getD 0) (10^26)

def targetB (k : Profile) (D A : RB) : TargetData :=
  ⟨D,A,constantB k,decimalB k 3,fractionB (denCoeff k)⟩

private theorem one_mem : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1

theorem constantB_mem {k : Profile} {i : ℕ} (hi : i ≤ degreeBound k) :
    (constantB k i).Mem (Rows.c k i) := by
  cases k
  · refine RB.mem_neg (RB.mem_add (RB.mem_add (RB.mem_add ?_
      (RB.mem_mul ?_ (cubicB_mem (by decide : 1 ≤ 3) hi)))
      (RB.mem_mul ?_ (cubicB_mem (by decide : 2 ≤ 3) hi)))
      (RB.mem_mul ?_ (cubicB_mem (by decide : 3 ≤ 3) hi)))
    · simpa using RB.mem_ofFrac 73 (q := 400) (by decide)
    · simpa using RB.mem_ofFrac 17 (q := 250) (by decide)
    · simpa using RB.mem_ofFrac 3 (q := 125) (by decide)
    · simpa using RB.mem_ofFrac 3 (q := 250) (by decide)
  · exact RB.mem_zero
  · simpa [constantB,Rows.c] using RB.mem_ofFrac 1 (q := 4) (by decide)
  · simpa [constantB,Rows.c] using RB.mem_ofFrac 1 (q := 20) (by decide)

theorem decimalB_mem (k : Profile) (j i : ℕ) :
    (decimalB k j i).Mem (Rows.entryAt k j i) := by
  have h := RB.mem_ofFrac ((((Rows.table k)[j]?).getD [])[i]?.getD 0)
    (q := 10^26) (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem targetB_valid (k : Profile) {D A : RB} {d a : ℝ}
    (hd : 1 ≤ d) (hD : D.Mem d) (hA : A.Mem a) :
    (targetB k D A).Valid k d a :=
  ⟨hD,le_trans zero_le_one (sigma_ge_one hd),hA,fun _ hi => constantB_mem hi,
    fun i _ => decimalB_mem k 3 i,fun _ hi => fractionB_mem (denCoeff_eq k) hi⟩

def repulsiveFreeB (S R : RB) : FreeBoxes :=
  ⟨R.mul ((RB.ofFrac 6 1000).mul ((RB.ofInt 1).sub S)),
    R.mul ((RB.ofFrac (-44) 100).mul ((RB.ofInt 1).add S)),RB.zero,RB.zero⟩

def freeB (k : Profile) (D S : RB) (i : ℕ) : FreeBoxes :=
  match k with
  | .plus | .minus => ⟨decimalB k 0 i,RB.zero,decimalB k 1 i,decimalB k 2 i⟩
  | .upper => repulsiveFreeB S (RB.ofInt 1)
  | .lower => repulsiveFreeB S ((RB.ofInt 1).sub
      (((cubicB k 1 i).mulInt 20).mul (invB ((sigmaB D).mulInt 21))))

theorem repulsiveFreeB_mem {S R : RB} {σ r : ℝ} (hS : S.Mem σ) (hR : R.Mem r) :
    (repulsiveFreeB S R).Mem (repulsiveFree σ r) := by
  refine ⟨RB.mem_mul hR (RB.mem_mul ?_ (RB.mem_sub one_mem hS)),
    RB.mem_mul hR (RB.mem_mul ?_ (RB.mem_add one_mem hS)),RB.mem_zero,RB.mem_zero⟩
  · simpa using RB.mem_ofFrac 6 (q := 1000) (by decide)
  · simpa using RB.mem_ofFrac (-44) (q := 100) (by decide)

theorem freeB_mem {k : Profile} {D S : RB} {d σ : ℝ} {i : ℕ}
    (hd : 1 ≤ d) (hD : D.Mem d) (hS : S.Mem σ) (hi : i ≤ degreeBound k) :
    (freeB k D S i).Mem (Rows.free k d σ i) := by
  cases k
  · exact ⟨decimalB_mem .plus 0 i,RB.mem_zero,decimalB_mem .plus 1 i,decimalB_mem .plus 2 i⟩
  · exact ⟨decimalB_mem .minus 0 i,RB.mem_zero,decimalB_mem .minus 1 i,decimalB_mem .minus 2 i⟩
  · exact repulsiveFreeB_mem hS one_mem
  · unfold Rows.free freeB
    dsimp only
    rw [div_eq_mul_inv]
    refine repulsiveFreeB_mem hS (RB.mem_sub one_mem (RB.mem_mul ?_
      (inv_mem ?_ (by linarith [sigma_ge_one hd]))))
    · simpa [Rows.sRow] using RB.mem_mulInt 20 (cubicB_mem (by decide : 1 ≤ 3) hi)
    · simpa using RB.mem_mulInt 21 (sigma_mem hD)

def upperB (D : RB) : RB :=
  ((qB 1).mul (rbexp (sigmaB D))).mul (invB (((sigmaB D).divNat 4).add (RB.ofInt 1)))

def lowerB (D : RB) : RB :=
  ((qB 1).mul (rbexp (sigmaB D))).mul (invB (((sigmaB D).mulInt 21).divNat 20))

theorem upperB_mem {D : RB} {d : ℝ} (hd : 1 ≤ d) (hD : D.Mem d) :
    (upperB D).Mem (upperAmplitude d) := by
  rw [upperAmplitude,div_eq_mul_inv]
  refine RB.mem_mul (RB.mem_mul (q_mem (n := 1) (by decide)) (mem_rbexp (sigma_mem hD)))
    (inv_mem (RB.mem_add ?_ one_mem) (by linarith [sigma_ge_one hd]))
  simpa using RB.mem_divNat (k := 4) (by decide) (sigma_mem hD)

theorem lowerB_mem {D : RB} {d : ℝ} (hd : 1 ≤ d) (hD : D.Mem d) :
    (lowerB D).Mem (lowerAmplitude d) := by
  rw [lowerAmplitude,div_eq_mul_inv]
  refine RB.mem_mul (RB.mem_mul (q_mem (n := 1) (by decide)) (mem_rbexp (sigma_mem hD)))
    (inv_mem ?_ (by linarith [sigma_ge_one hd]))
  simpa using RB.mem_divNat (k := 20) (by decide) (RB.mem_mulInt 21 (sigma_mem hD))

end Compact
end
end TriangularVortexLattices.ExactCertificates
