import ExactCertificates.JetBalls

/-!
# Periodic part of the Fourier enclosure

After grouping equal frequencies each core column requires only sixteen
different waves. Both signs use the same differentiated wave table.
-/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Spectrum Pole Interpolation MeasureTheory
open scoped Real
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

noncomputable section
def coreWave (d : ℕ) (t y : ℝ) :=
  let u := (coreWidth y)⁻¹
  (rate u)^d * u * Complex.exp (rate u * t)

section
attribute [local instance] Expansion.finiteMeasure Expansion.finiteSingleton

theorem transformed_expansion {ι : Type} [Fintype ι] (E : Expansion ι) (d : ℕ) (t : ℝ) :
    iteratedDeriv d E.coreDual t = (∑ i, E.a i * coreWave d t (E.u i)).re := by
  rw [Expansion.coreDual,Waves.iterated]
  simp only [Waves.moment, integral_count]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Waves.term,Waves.coeff]
  change (rate (coreWidth (E.u i))⁻¹)^d * ((coreWidth (E.u i))⁻¹ * E.a i) *
    Complex.exp (rate (coreWidth (E.u i))⁻¹ * t) = _
  unfold coreWave
  ring
end

def weight (j : Order) : ℂ :=
  match j with
  | .simple => (κ:ℂ)*Complex.I
  | .double => -2*(κ:ℂ)^2

def poly (j : Order) (f : ℕ → ℂ) (k : ℕ) :=
  match j with
  | .simple => ∑ i : Fin k, (f i.val + f (i.val+1))
  | .double => ∑ i : Fin k, (f 0 + ∑ l : Fin i.val, (f (l.val+1) + f (l.val+1)))

def shiftedWave (d : ℕ) (t n : ℝ) (l : ℕ) :=
  phase (l/18) (-n) * coreWave d t (l/18)

theorem periodic_expansion (j : Order) (n : ℤ) (d : ℕ) (t : ℝ) :
    iteratedDeriv d (periodicDual j n) t =
    (∑ k, shifted k n * weight j * poly j (shiftedWave d t n) k.val).re := by
  cases j
  · rw [periodicDual,transformed_expansion,Fintype.sum_sigma]
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type,poly,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [simpleExpansion,sFreq,ite_true,Bool.false_eq_true,ite_false,weight,
      shiftedWave,mul_add,mul_assoc]
  · rw [periodicDual,transformed_expansion,Fintype.sum_sigma]
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_sigma,poly,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_option,Fintype.sum_prod_type,mul_add,Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [doubleExpansion,dFreq,weight,shiftedWave,mul_assoc]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_bool]
    simp only [doubleExpansion,dFreq,weight,shiftedWave,mul_add,mul_assoc]
end

def weightB (j : Order) :=
  match j with
  | .simple => (CB.ofRB kappaB).mul ic
  | .double => (powC (CB.ofRB kappaB) 2).mulInt (-2)

def polyB (j : Order) (f : ℕ → CB) (k : ℕ) :=
  match j with
  | .simple => sumCB (fun i => (f i).add (f (i+1))) k
  | .double => sumCB (fun i => (f 0).add
      (sumCB (fun l => (f (l+1)).add (f (l+1))) i)) k

def coreWaveB (d : ℕ) (t y : RB) :=
  let u := lamB HB₀ y
  waveB u u d t

def shiftedWaveB (d : ℕ) (t n : RB) (l : ℕ) :=
  (phaseB (uB l) n.neg).mul (coreWaveB d t (uB l))

def periodicB (j : Order) (n : ℤ) (d : ℕ) (t : RB) :=
  (sumC fun k : Fin 16 => ((shiftB k (RB.ofInt n)).mul (weightB j)).mul
     (polyB j (shiftedWaveB d t (RB.ofInt n)) k.val)).reB

theorem weight_mem (j : Order) : (weightB j).Mem (weight j) := by
  cases j
  · exact CB.mem_mul (CB.mem_ofRB kappa_mem) ic_mem
  · simpa [weightB,weight] using CB.mem_mulInt (-2) (pow_mem (CB.mem_ofRB kappa_mem) 2)

theorem poly_mem (j : Order) {F : ℕ → CB} {f : ℕ → ℂ}
    (h : ∀ i, (F i).Mem (f i)) (k : ℕ) : (polyB j F k).Mem (poly j f k) := by
  cases j
  · rw [poly, Fin.sum_univ_eq_sum_range (fun i => f i + f (i+1)) k]
    exact mem_sumCB (fun i _ => CB.mem_add (h i) (h (i+1)))
  · have he (i : ℕ) := Fin.sum_univ_eq_sum_range (fun l => f (l+1) + f (l+1)) i
    rw [poly]
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun i => f 0 + ∑ l ∈ Finset.range i, (f (l+1)+f (l+1))) k]
    exact mem_sumCB (fun _ _ => CB.mem_add (h 0) (mem_sumCB
      (fun l _ => CB.mem_add (h _) (h _))))

theorem coreWave_mem (d : ℕ) {T Y : RB} {t y : ℝ} (ht : T.Mem t) (hy : Y.Mem y) :
    (coreWaveB d T Y).Mem (coreWave d t y) := by
  have hu := lam_mem H_mem hy (by norm_num [H])
  exact wave_mem hu hu d ht

theorem periodic_mem (j : Order) (n : ℤ) (d : ℕ) {T : RB} {t : ℝ} (ht : T.Mem t) :
    (periodicB j n d T).Mem (iteratedDeriv d (periodicDual j n) t) := by
  rw [periodic_expansion]
  apply CB.mem_reB
  apply sum_mem
  intro k
  refine CB.mem_mul (CB.mem_mul (shifted_mem k (RB.mem_ofInt n)) (weight_mem j)) ?_
  apply poly_mem
  intro i
  exact CB.mem_mul (phase_mem (u_mem i) (RB.mem_neg (RB.mem_ofInt n)))
    (coreWave_mem d ht (u_mem i))

theorem periodic_coordinate (j : Order) (n m : ℤ) (b : Bool) (hm : m%36 ∈ residues) :
    (jetB m (periodicB j n 0 (RB.ofInt m)) (periodicB j n 1 (RB.ofInt m)) b).Mem
      (coordinate (periodicDual j n) m b) := by
  have hv := periodic_mem j n 0 (RB.mem_ofInt m)
  have hd := periodic_mem j n 1 (RB.mem_ofInt m)
  rw [iteratedDeriv_zero] at hv
  rw [iteratedDeriv_one] at hd
  exact jet_mem hm hv hd b

end TriangularVortexLattices.ExactCertificates.Bounds
