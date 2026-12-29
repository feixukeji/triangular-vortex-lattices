import ExactCertificates.SeedSound

/-!
# Accuracy of the sampled quarter-step and integer-step waves
-/
namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Spectrum Pole Quadrature Packed
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

def seedTime (r : ℕ) : ℝ := if r < 8 then (r:ℝ)/4 else ↑(r-6 : ℕ)

def seedTerm (s i : ℕ) : ℂ :=
  ((1/72 * Quadrature.w (s%56) : ℝ) : ℂ) *
    waveAt true (i%2) (seedTime (i/2)) (yAt (s/56) (s%56))

private theorem cb_seed_eq {b : CB} {x y : ℂ} (h : b.Mem x) (e : x = y) : b.Mem y := e ▸ h

private theorem seed_power {V : CB} {v : ℂ} (hv : V.Mem v) (r : ℕ) :
    let q := cbexp (V.mulRB (RB.ofFrac 1 4))
    (if r < 8 then powC q r else powC (powC q 4) (r-6)).Mem
      (Complex.exp (v * seedTime r)) := by
  have hq : (RB.ofFrac 1 4).Mem (1/4) := by simpa using RB.mem_ofFrac 1 (q := 4) (by decide)
  have hc := mem_cbexp (CB.mem_mulRB hq hv)
  dsimp only [seedTime]
  split
  · refine cb_seed_eq (pow_mem hc r) ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · refine cb_seed_eq (pow_mem (pow_mem hc 4) (r-6)) ?_
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring

theorem seedWave_mem (s i : ℕ) : (seedWave s i).Mem (seedTerm s i) := by
  have hu := lam_mem h_mem (y_mem (s/56) (s%56)) (by norm_num [h])
  have hv := rate_mem hu
  have hp := seed_power hv (i/2)
  have ha := CB.mem_mul (CB.mem_mulRB (wt_mem (s%56)) hu) hp
  unfold seedWave seedTerm waveAt waveWidth waveAmplitude Quadrature.width ordinate
  simp only [↓reduceIte]
  by_cases hi : i%2 = 1
  · rw [ite_eq_left hi,hi,pow_one]
    refine cb_seed_eq (CB.mem_mul ha hv) ?_
    ring
  · rw [ite_eq_right hi,show i%2 = 0 by omega,pow_zero]
    refine cb_seed_eq ha ?_
    ring

theorem seedDensity_mem (s j : ℕ) : (seedDensity s j).Mem (densityTerm s j) := by
  unfold seedDensity
  split
  · rename_i hs
    rw [storedDensity_eq _ _ hs.1 hs.2]
    exact shiftedDensity_mem _ _
  · exact shiftedDensity_mem _ _

def seedX (b s i : ℕ) : ℂ :=
  if b < 8 then seedTerm s (20*b+i)
  else if i < 2 then densityTerm s (54+i) else 0

def seedY (b s j : ℕ) : ℂ :=
  if b < 8 then densityTerm s j
  else if 54*(b-8)+j < 184 then seedTerm s (54*(b-8)+j) else 0

private theorem seedF_mem (b s i : ℕ) : (seedF b s i).Mem (seedX b s i) := by
  unfold seedF seedX
  split
  · exact seedWave_mem _ _
  split
  · exact seedDensity_mem _ _
  · exact CB.mem_zero

private theorem seedG_mem (b s j : ℕ) : (seedG b s j).Mem (seedY b s j) := by
  unfold seedG seedY
  split
  · exact seedDensity_mem _ _
  split
  · exact seedWave_mem _ _
  · exact CB.mem_zero

private theorem seed_sizes {s : ℕ} (hs : goodSeed s) (b : ℕ) :
    (∀ i < 20, seedSized (seedF b s i)) ∧ (∀ j < 54, seedSized (seedG b s j)) := by
  constructor
  · intro i hi
    unfold seedF
    split
    · exact hs.1 ⟨_,by omega⟩
    split
    · exact hs.2 ⟨_,by omega⟩
    · exact (by decide : seedSized CB.zero)
  · intro j hj
    unfold seedG
    split
    · exact hs.2 ⟨_,by omega⟩
    split
    · exact hs.1 ⟨_,by omega⟩
    · exact (by decide : seedSized CB.zero)

theorem SeedValid.block_mem {p : SeedData} (hp : SeedValid 0 1680 p)
    (b i j : ℕ) (hb : b < 12) (hi : i < 20) (hj : j < 54) :
    (seedPackedB (p b) 1680 i j).Mem
      (∑ s ∈ Finset.range 1680, seedX b s i * seedY b s j).re := by
  have he : p b = seedPack 0 1680 b := hp.2 ⟨b,hb⟩
  unfold seedPack at he
  simp only [Nat.zero_add] at he
  apply seedPackedB_mem (seedF b) (seedG b) (seedX b) (seedY b) (seedF_mem b)
    (seedG_mem b) he le_rfl hi hj
  intro s hs
  apply seed_sizes
  simpa only [Nat.zero_add] using hp.1 ⟨s,hs⟩

theorem samples_seed_eq (i j : ℕ) :
    bandSum true (which j) (freq j) (seedTime (i/2)) (i%2) =
      ∑ s ∈ Finset.range 1680, seedTerm s i * densityTerm s j := by
  rw [collect_samples, ← Fin.sum_univ_eq_sum_range
    (fun s => seedTerm s i * densityTerm s j)]
  rw [← (finProdFinEquiv (m := 30) (n := 56)).sum_comp
    (fun s => seedTerm s.val i * densityTerm s.val j), Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hq : ((finProdFinEquiv (a,b)).val / 56) = a.val := by
    exact congrArg (fun p : Fin 30 × Fin 56 => p.1.val) (finProdFinEquiv.symm_apply_apply (a,b))
  have hr : ((finProdFinEquiv (a,b)).val % 56) = b.val := by
    exact congrArg (fun p : Fin 30 × Fin 56 => p.2.val) (finProdFinEquiv.symm_apply_apply (a,b))
  simp only [seedTerm,densityTerm,hq,hr,Int.cast_natCast,mul_assoc]

end
end TriangularVortexLattices.ExactCertificates.Bounds

