import ExactCertificates.WaveBalls
import ExactIntegration.QuadratureProfiles

/-!
# Verifiable evaluation of all the nonperiodic Fourier jets

Reorder the sums so that the wave on the transformed side is independent
of the pole. The two suffix sums are constant across each panel, including
the last two panels where only the last frequency is active.
-/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Spectrum Pole Quadrature
open scoped Real
set_option maxHeartbeats 850000
set_option maxRecDepth 4000

noncomputable section

def suffix (i : ℕ) (n : ℝ) (first : Bool) :=
  ∑ m : Fin 16, if i < 2*m.val then
    (if first then shifted m n * (periodicExpansion.u m : ℂ) else shifted m n) else 0

def densityAt (j : Order) (i : ℕ) (n y : ℝ) : ℂ :=
  phase (-y) n *
  match j with
  | .simple => (π:ℂ)*Complex.I * suffix i n false
  | .double => -(π:ℂ)^2 * (suffix i n true - y * suffix i n false)

def waveAt (dual : Bool) (k : ℕ) (t y : ℝ) :=
  let z := waveWidth dual y
  rate z ^ k * waveAmplitude dual y * Complex.exp (rate z * t)

def yAt (i r : ℕ) := Quadrature.midpoint i + 1/72 * x r

theorem density_eq (j : Order) (i : ℕ) (n y : ℝ) :
    densityAt j i n y = ∑ m : Fin 16, if i < 2*m.val then
      coefficient j (periodicExpansion.a m) (periodicExpansion.u m) n y else 0 := by
  have he (m : Fin 16) : Complex.exp ((π:ℂ)*Complex.I*((periodicExpansion.u m:ℂ)-y)*n) =
      phase (periodicExpansion.u m) n * phase (-y) n := by
    rw [phase,phase,← Complex.exp_add]
    congr 1
    push_cast
    ring
  cases j <;> simp only [densityAt, suffix, ite_true, Bool.false_eq_true, ite_false,
    Finset.mul_sum, ← Finset.sum_sub_distrib] <;>
    refine Finset.sum_congr rfl fun m _ => ?_ <;>
    by_cases ha : i < 2*m.val <;>
    simp only [ha,ite_true,ite_false, coefficient, he, poleAmplitude, shifted] <;> ring

theorem collect_samples (dual : Bool) (j : Order) (n : ℤ) (t : ℝ) (k : ℕ) :
    bandSum dual j n t k =
    ∑ i ∈ Finset.range 30, ∑ r ∈ Finset.range 56,
      ((1/72 * Quadrature.w r : ℝ) : ℂ) *
      (waveAt dual k t (yAt i r) * densityAt j i n (yAt i r)) := by
  have he (m : Fin 16) :
      waveSum dual j (periodicExpansion.a m) m.val n t k =
      ∑ i ∈ Finset.range 30, ∑ r ∈ Finset.range 56,
        ((1/72 * Quadrature.w r : ℝ) : ℂ) * (waveAt dual k t (yAt i r) *
          (if i < 2*m.val then coefficient j (periodicExpansion.a m)
              (periodicExpansion.u m) n (yAt i r) else 0)) := by
    unfold waveSum
    symm
    refine (Finset.sum_subset (Finset.range_mono (show 2*m.val ≤ 30 by omega))
      (f := fun i => ∑ r ∈ Finset.range 56,
        ((1/72 * Quadrature.w r : ℝ) : ℂ) * (waveAt dual k t (yAt i r) *
          (if i < 2*m.val then coefficient j (periodicExpansion.a m)
            (periodicExpansion.u m) n (yAt i r) else 0)))
      (fun i _ hi => by simp [show ¬i < 2*m.val from fun h => hi (Finset.mem_range.mpr h)])).symm.trans ?_
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold sample
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ite_eq_left (Finset.mem_range.mp hi)]
    change _ = ((1/72 * Quadrature.w r : ℝ) : ℂ) *
      jetWave dual j (periodicExpansion.a m) (periodicExpansion.u m) n t k (yAt i r)
    unfold jetWave waveAt
    ring
  unfold bandSum
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [density_eq, Finset.mul_sum, Finset.mul_sum]
end

def suffixB (i : ℕ) (n : RB) (first : Bool) :=
  sumC fun m : Fin 16 => if i < 2*m.val then
    (if first then (shiftB m n).mul (CB.ofRB (uB m.val)) else shiftB m n) else CB.zero

def densityB (j : Order) (i : ℕ) (n y : RB) :=
  (phaseB y.neg n).mul (match j with
    | .simple => (cpi.mul ic).mul (suffixB i n false)
    | .double => ((powC cpi 2).mulInt (-1)).mul
        ((suffixB i n true).sub ((suffixB i n false).mulRB y)))

def yB (i r : ℕ) :=
  ((RB.ofFrac i 36).add (RB.ofFrac 1 72)).add
    ((RB.ofFrac 1 72).mul (RB.ofFrac (X r) (2^224)))

def wtB (r : ℕ) := (RB.ofFrac 1 72).mul (RB.ofFrac (Quadrature.W r) (2^224))
def widthB (y : RB) := (CB.mk2 hB y.neg).mulRB betaB

def waveAtB (dual : Bool) (k : ℕ) (t y : RB) :=
  if dual then
    let z := lamB hB y
    waveB z z k t
  else waveB (widthB y) CB.one k t

def bandB (dual : Bool) (j : Order) (n : ℤ) (t : RB) (k : ℕ) :=
  sumCB (fun i => sumCB (fun r =>
    let y := yB i r
    ((waveAtB dual k t y).mul (densityB j i (RB.ofInt n) y)).mulRB (wtB r)) 56) 30

theorem suffix_mem (i : ℕ) {N : RB} {n : ℝ} (hn : N.Mem n) (b : Bool) :
    (suffixB i N b).Mem (suffix i n b) := by
  apply sum_mem
  intro m
  split
  · split
    · exact CB.mem_mul (shifted_mem m hn) (CB.mem_ofRB (u_mem m.val))
    · exact shifted_mem m hn
  · exact CB.mem_zero

theorem density_mem (j : Order) (i : ℕ) {N Y : RB} {n y : ℝ} (hn : N.Mem n) (hy : Y.Mem y) :
    (densityB j i N Y).Mem (densityAt j i n y) := by
  refine CB.mem_mul (phase_mem (RB.mem_neg hy) hn) ?_
  cases j
  · exact CB.mem_mul (CB.mem_mul cpi_mem ic_mem) (suffix_mem i hn false)
  · have hh : ((powC cpi 2).mulInt (-1)).Mem (-(π:ℂ)^2) := by
      simpa using CB.mem_mulInt (-1) (pow_mem cpi_mem 2)
    exact CB.mem_mul hh (CB.mem_sub (suffix_mem i hn true)
      (CB.mem_mulRB hy (suffix_mem i hn false)))

theorem dyadic_mem (p : ℤ) : (RB.ofFrac p (2^224)).Mem ((p:ℝ) / Quadrature.scale) := by
  have he : (Quadrature.scale : ℝ) = ((2^224:ℕ) : ℝ) := by
    rw [Quadrature.scale,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  rw [he]
  exact RB.mem_ofFrac p (by positivity)

theorem y_mem (i r : ℕ) : (yB i r).Mem (yAt i r) := by
  have hm : (RB.ofFrac 1 72).Mem (1/72) := by
    simpa using RB.mem_ofFrac 1 (q := 72) (by decide)
  have he : (RB.ofFrac i 36).Mem (edge i) := by
    simpa [edge] using RB.mem_ofFrac (i:ℤ) (q := 36) (by decide)
  have hx : (RB.ofFrac (X r) (2^224)).Mem (x r) := by
    exact dyadic_mem (X r)
  exact RB.mem_add (RB.mem_add he hm) (RB.mem_mul hm hx)

theorem wt_mem (r : ℕ) : (wtB r).Mem (1/72 * Quadrature.w r) := by
  have hm : (RB.ofFrac 1 72).Mem (1/72) := by
    simpa using RB.mem_ofFrac 1 (q := 72) (by decide)
  have hw : (RB.ofFrac (Quadrature.W r) (2^224)).Mem (Quadrature.w r) := by
    exact dyadic_mem (Quadrature.W r)
  exact RB.mem_mul hm hw

theorem waveAt_mem (dual : Bool) (k : ℕ) {T Y : RB} {t y : ℝ} (ht : T.Mem t) (hy : Y.Mem y) :
    (waveAtB dual k T Y).Mem (waveAt dual k t y) := by
  cases dual
  · have hw : (widthB Y).Mem (width y) := by
      simpa [widthB,Quadrature.width, sub_eq_add_neg] using
        CB.mem_mulRB beta_mem (CB.mem_mk2 h_mem (RB.mem_neg hy))
    exact wave_mem hw CB.mem_one k ht
  · have hl := lam_mem h_mem hy (by norm_num [h])
    exact wave_mem hl hl k ht

theorem band_mem (dual : Bool) (j : Order) (n : ℤ) {T : RB} {t : ℝ} (ht : T.Mem t) (k : ℕ) :
    (bandB dual j n T k).Mem (bandSum dual j n t k) := by
  rw [collect_samples]
  refine mem_sumCB fun i _ => mem_sumCB fun r _ => ?_
  exact CB.mem_mulRB (wt_mem r) (CB.mem_mul (waveAt_mem dual k ht (y_mem i r))
    (density_mem j i (RB.mem_ofInt n) (y_mem i r)))

end TriangularVortexLattices.ExactCertificates.Bounds
