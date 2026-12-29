import ExactCertificates.Indexing

/-!
# Separated quadrature factors for the top right interpolation block

There are 20 value/derivative rows and 54 non-periodic columns. For
each of the 1680 integration points only two complex exponentials are
needed. Integer powers recover the node and frequency dependence.
-/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Spectrum Pole Interpolation Quadrature
open scoped Real
set_option maxHeartbeats 750000
set_option maxRecDepth 4500

def squareC (a : CB) := a.mul a

def binPow (z : CB) : ℕ → ℕ → CB
  | 0,n => powC z n
  | k+1,n => if n = 0 then CB.one else
    (squareC (binPow z k (n/2))).mul (if n%2 = 1 then z else CB.one)

theorem binPow_mem {z : CB} {a : ℂ} (h : z.Mem a) (k n : ℕ) :
    (binPow z k n).Mem (a^n) := by
  induction k generalizing n with
  | zero => exact pow_mem h n
  | succ k ih =>
    rw [binPow]
    split
    · subst n; rw [pow_zero]; exact CB.mem_one
    have hp : (squareC (binPow z k (n/2))).Mem (a^(n/2+n/2)) := by
      rw [pow_add]
      exact CB.mem_mul (ih _) (ih _)
    split
    · exact (show a ^ n = a ^ (n / 2 + n / 2) * a from by
        rw [← pow_succ]; congr 1; omega) ▸ CB.mem_mul hp h
    · have he : a^n = a^(n/2+n/2) * 1 := by rw [mul_one]; congr 1; omega
      rw [he]
      exact CB.mem_mul hp CB.mem_one

def freq (j : ℕ) := (listedNode (20+j)).toNat
def position (i : ℕ) := (listedNode i).toNat
def which (j : ℕ) := order (listedSlope (20+j))
def derivNo (i : ℕ) := if listedSlope i then 1 else 0

def ordinate (s : ℕ) := yB (s/56) (s%56)
def weightedWave (s i : ℕ) :=
  let y := ordinate s
  let u := lamB hB y
  let v := rateB u
  let a := (u.mulRB (wtB (s%56))).mul (binPow (cbexp v) 5 (position i))
  if listedSlope i then a.mul v else a

def phasePower (s j : ℕ) :=
  binPow (phaseB (ordinate s).neg (RB.ofInt 1)) 7 (freq j)

def shiftedDensity (s j : ℕ) :=
  let y := ordinate s
  let n := RB.ofInt (freq j)
  let a := suffixB (s/56) n false
  let b := suffixB (s/56) n true
  (phasePower s j).mul (match which j with
    | .simple => (cpi.mul ic).mul a
    | .double => ((powC cpi 2).mulInt (-1)).mul (b.sub (a.mulRB y)))

noncomputable section

def waveTerm (s i : ℕ) : ℂ :=
  ((1/72 * Quadrature.w (s%56) : ℝ) : ℂ) *
    waveAt true (derivNo i) (position i) (yAt (s/56) (s%56))

def densityTerm (s j : ℕ) : ℂ :=
  densityAt (which j) (s/56) (freq j) (yAt (s/56) (s%56))

private theorem cb_eq {b : CB} {x y : ℂ} (h : b.Mem x) (e : x = y) : b.Mem y := e ▸ h

theorem weightedWave_mem (s i : ℕ) : (weightedWave s i).Mem (waveTerm s i) := by
  have hu := lam_mem h_mem (y_mem (s/56) (s%56)) (by norm_num [h])
  have hv := rate_mem hu
  have hp := binPow_mem (mem_cbexp hv) 5 (position i)
  have ha := CB.mem_mul (CB.mem_mulRB (wt_mem (s%56)) hu) hp
  rw [← Complex.exp_nat_mul] at ha
  unfold weightedWave waveTerm waveAt derivNo waveWidth waveAmplitude Quadrature.width ordinate
  simp only [↓reduceIte]
  split
  · refine cb_eq (CB.mem_mul ha hv) ?_
    push_cast; ring
  · refine cb_eq ha ?_
    push_cast; ring

theorem phasePower_mem (s j : ℕ) :
    (phasePower s j).Mem (phase (-(yAt (s/56) (s%56))) (freq j)) := by
  have h1 : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1
  have he := binPow_mem (phase_mem (RB.mem_neg (y_mem (s/56) (s%56))) h1) 7 (freq j)
  unfold phase at *
  rw [← Complex.exp_nat_mul,Complex.ofReal_one,mul_one,mul_comm (↑(freq j) : ℂ)] at he
  push_cast
  exact he

theorem shiftedDensity_mem (s j : ℕ) : (shiftedDensity s j).Mem (densityTerm s j) := by
  have hn : (RB.ofInt (freq j)).Mem (freq j) := by simpa using RB.mem_ofInt (freq j)
  unfold shiftedDensity densityTerm densityAt
  refine CB.mem_mul (phasePower_mem s j) ?_
  cases which j
  · exact CB.mem_mul (CB.mem_mul cpi_mem ic_mem) (suffix_mem _ hn false)
  · have hh : ((powC cpi 2).mulInt (-1)).Mem (-(π:ℂ)^2) := by
      simpa using CB.mem_mulInt (-1) (pow_mem cpi_mem 2)
    exact CB.mem_mul hh (CB.mem_sub (suffix_mem _ hn true)
      (CB.mem_mulRB (y_mem _ _) (suffix_mem _ hn false)))

theorem samples_eq (i j : ℕ) :
    bandSum true (which j) (freq j) (position i) (derivNo i) =
      ∑ s ∈ Finset.range 1680, waveTerm s i * densityTerm s j := by
  rw [collect_samples, ← Fin.sum_univ_eq_sum_range
    (fun s => waveTerm s i * densityTerm s j)]
  rw [← (finProdFinEquiv (m := 30) (n := 56)).sum_comp
    (fun s => waveTerm s.val i * densityTerm s.val j), Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hq : ((finProdFinEquiv (a,b)).val / 56) = a.val := by
    exact congrArg (fun p : Fin 30 × Fin 56 => p.1.val) (finProdFinEquiv.symm_apply_apply (a,b))
  have hr : ((finProdFinEquiv (a,b)).val % 56) = b.val := by
    exact congrArg (fun p : Fin 30 × Fin 56 => p.2.val) (finProdFinEquiv.symm_apply_apply (a,b))
  simp only [waveTerm,densityTerm,hq,hr,Int.cast_natCast,mul_assoc]

end
end TriangularVortexLattices.ExactCertificates.Bounds
