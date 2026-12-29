import ExactCertificates.WaveBalls
import ExactCertificates.Blocks

/-!
# Certified normalization and the direct part of the interpolation block

Differentiating the exact Fourier polynomial computes Q and the third
derivative simultaneously. Aliases of core columns in later periods
are retained.
-/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Spectrum Pole Interpolation
open scoped Real
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

noncomputable section

theorem periodic_moment (d : ℕ) :
    iteratedDeriv d periodicProduct = fun t =>
      (∑ k, periodicExpansion.a k * ((π:ℂ) * Complex.I * periodicExpansion.u k)^d *
        phase (periodicExpansion.u k) t).re := by
  induction d with
  | zero =>
    rw [iteratedDeriv_zero, ← periodicExpansion_value]
    simp only [pow_zero, mul_one]
    rfl
  | succ d ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    let E := periodicExpansion
    have hh (k : Fin 16) (_ : k ∈ Finset.univ) : HasDerivAt
        (fun t => E.a k * ((π:ℂ)*Complex.I*E.u k)^d * phase (E.u k) t)
        (E.a k * ((π:ℂ)*Complex.I*E.u k)^(d+1) * phase (E.u k) t) t := by
      have he : phase (E.u k) = fun x => phase x (E.u k) := by
        funext x; unfold phase; congr 1; ring
      rw [he]
      exact ((phase_deriv (E.u k) t).const_mul
        (E.a k * ((π:ℂ)*Complex.I*E.u k)^d)).congr_deriv (by ring)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.fun_sum hh)).deriv

end

def productB (d : ℕ) (n : ℤ) :=
  (sumC fun k : Fin 16 =>
    ((aB k).mul (powC ((cpi.mul ic).mul (CB.ofRB (uB k.val))) d)).mul
      (phaseB (uB k.val) (RB.ofInt n))).reB

def qB (n : ℤ) := (productB 2 n).divNat 2
def jetRateB (n : ℤ) := if n ∈ coreNodes then piR.mul (HB₀.sub hB) else RB.zero
def factorB (n : ℤ) :=
  (rbexp ((jetRateB n).mul (RB.ofInt n))).mul (invB (qB n))
def shiftJetB (n : ℤ) :=
  (jetRateB n).sub (((productB 3 n).divNat 6).mul (invB (qB n)))
def jetB (m : ℤ) (v d : RB) (b : Bool) :=
  (factorB m).mul (if b then d.add ((shiftJetB m).mul v) else v)

theorem product_mem (d : ℕ) (n : ℤ) :
    (productB d n).Mem (iteratedDeriv d periodicProduct n) := by
  rw [periodic_moment d]
  apply CB.mem_reB
  apply sum_mem
  intro k
  exact CB.mem_mul (CB.mem_mul (a_mem k) (pow_mem
    (CB.mem_mul (CB.mem_mul cpi_mem ic_mem) (CB.mem_ofRB (u_mem _))) d))
    (phase_mem (u_mem _) (RB.mem_ofInt n))

theorem q_mem {n : ℤ} (hn : n % 36 ∈ residues) : (qB n).Mem (nodeQ (n%36)) := by
  rw [← (periodicProduct_jets hn).2.2.1]
  simpa [qB] using RB.mem_divNat (k := 2) (by decide) (product_mem 2 n)

theorem jetRate_mem (n : ℤ) : (jetRateB n).Mem (jetRate n) := by
  unfold jetRateB jetRate
  split
  · exact RB.mem_mul mem_piR (RB.mem_sub H_mem h_mem)
  · exact RB.mem_zero

theorem qInv_mem {n : ℤ} (hn : n % 36 ∈ residues) : (invB (qB n)).Mem (nodeQ (n%36))⁻¹ :=
  inv_mem (q_mem hn) ((show (1:ℝ)/10 ≤ 1/7 by norm_num).trans (nodeQ_lower hn).le)

theorem factor_mem {n : ℤ} (hn : n % 36 ∈ residues) :
    (factorB n).Mem (Real.exp (jetRate n * n) / nodeQ (n%36)) := by
  rw [div_eq_mul_inv]
  exact RB.mem_mul (mem_rbexp (RB.mem_mul (jetRate_mem n) (RB.mem_ofInt n))) (qInv_mem hn)

theorem shiftJet_mem {n : ℤ} (hn : n % 36 ∈ residues) :
    (shiftJetB n).Mem (jetShift n) := by
  rw [jetShift, ← div_div, div_eq_mul_inv _ (nodeQ _)]
  have ha := RB.mem_divNat (k := 6) (by decide) (product_mem 3 n)
  simp only [Nat.cast_ofNat] at ha
  exact RB.mem_sub (jetRate_mem n) (RB.mem_mul ha (qInv_mem hn))

theorem jet_mem {m : ℤ} (hm : m % 36 ∈ residues) {v d : RB} {x y : ℝ}
    (hv : v.Mem x) (hd : d.Mem y) (b : Bool) :
    (jetB m v d b).Mem (project (nodeJet m x y) b) := by
  cases b
  · exact RB.mem_mul (factor_mem hm) hv
  · exact RB.mem_mul (factor_mem hm) (RB.mem_add hd (RB.mem_mul (shiftJet_mem hm) hv))

def aliasB (j : Order) (m : ℤ) (b : Bool) : RB :=
  let a := (jetRateB m).sub (piR.mul (HB₀.sub hB))
  let w := rbexp (a.mul (RB.ofInt m))
  match j with
  | .simple => if b then w else RB.zero
  | .double => if b then w.mul a else w

def directB (m n : ℤ) (b c : Bool) :=
  if n ∈ coreNodes then
    if m%36 = n%36 then aliasB (order c) m b else RB.zero
  else
    if m = n ∧ b = c then RB.ofInt 1 else RB.zero

theorem alias_mem (j : Order) (m : ℤ) (b : Bool) :
    (aliasB j m b).Mem (project (aliasJet j m) b) := by
  have ha := RB.mem_sub (jetRate_mem m) (RB.mem_mul mem_piR (RB.mem_sub H_mem h_mem))
  have hw := mem_rbexp (RB.mem_mul ha (RB.mem_ofInt m))
  cases j <;> cases b
  · exact RB.mem_zero
  · exact hw
  · exact hw
  · exact RB.mem_mul hw ha

theorem direct_mem {m n : ℤ} (hm : m % 36 ∈ residues) (hn : n % 36 ∈ residues)
    (b c : Bool) : (directB m n b c).Mem (coordinate (direct n c) m b) := by
  unfold directB coordinate direct
  by_cases hc : n ∈ coreNodes
  · rw [ite_eq_left hc,ite_eq_left hc,periodic_jet _ hn hm]
    split
    · exact alias_mem _ _ _
    · cases b <;> exact RB.mem_zero
  · rw [ite_eq_right hc,ite_eq_right hc,direct_jet _ hn hc hm]
    have ho : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1
    by_cases he : m = n <;> cases b <;> cases c <;>
      simp only [he, and_true, and_false, Bool.false_eq_true, Bool.true_eq_false,
        ite_true, ite_false, project, order, Order.unit, Prod.fst_zero, Prod.snd_zero] <;>
      first | exact RB.mem_zero | exact ho

end TriangularVortexLattices.ExactCertificates.Bounds
