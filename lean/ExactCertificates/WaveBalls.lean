import SQ.Num.FixSound
import ExactCertificates.Matrix

/-!
# Fixed point enclosures of the Fourier waves

The real and complex numbers use the same dyadic scale. The only
reciprocal needed for the transformed wave has denominator H² + y²
or h² + y². A positive uniform lower bound also covers an enclosure
that is wider than the denominator.
-/

namespace TriangularVortexLattices.ExactCertificates.Bounds
open SQC Spectrum Pole
open scoped Real
set_option maxHeartbeats 800000

def betaB : RB := ⟨294693174213430241384087455685767077316, 1⟩
def hB := RB.ofFrac 17 50
def HB₀ := RB.ofFrac 27 50
def kappaB := piR.divNat 36
def invB (a : RB) : RB := if a.pos then a.inv else ⟨0, 10*2^128⟩
def betaInvB := betaB.inv
def ci (n : ℤ) := CB.ofRB (RB.ofInt n)
def cpi := CB.ofRB piR
def ic := CB.one.mulI

def powC (z : CB) : ℕ → CB
  | 0 => CB.one
  | n+1 => (powC z n).mul z

def sumC {ι : Type} [Fintype ι] (a : ι → CB) : CB :=
  ⟨∑ i, (a i).re, ∑ i, (a i).im, ∑ i, (a i).rad⟩

def phaseB (u t : RB) := cbexp ((cpi.mul ic).mul (CB.ofRB u) |>.mul (CB.ofRB t))
def omegaB := powC (phaseB (RB.ofFrac 1 18) (RB.ofInt 1)) 6
def aB (k : Fin 16) := (ci (coeffA k)).add (omegaB.mulInt (coeffB k))
def uB (k : ℕ) := RB.ofFrac k 18
def shiftB (k : Fin 16) (n : RB) := (aB k).mul (phaseB (uB k.val) n)

def lamB (b y : RB) :=
  (CB.mk2 b y).mulRB (betaInvB.mul (invB ((b.mul b).add (y.mul y))))

def rateB (v : CB) :=
  ((CB.ofRB hB).sub (v.mulRB betaInvB)).mulRB piR

def waveB (z a : CB) (k : ℕ) (t : RB) :=
  ((powC (rateB z) k).mul a).mul (cbexp ((rateB z).mul (CB.ofRB t)))

theorem beta_mem : betaB.Mem beta := by
  let m : ℝ := 294693174213430241384087455685767077316
  have hp : 0 ≤ beta * 2^128 := by have := beta_pos; positivity
  have hs : (beta * 2^128)^2 = 3/4 * ((2:ℝ)^128)^2 := by rw [mul_pow, beta_sq]
  have hl : m ≤ beta * 2^128 := le_of_sq_le_sq (by rw [hs]; norm_num [m]) hp
  have hu : beta * 2^128 ≤ m+1 :=
    le_of_sq_le_sq (by rw [hs]; norm_num [m]) (by unfold m; positivity)
  norm_num [RB.Mem, betaB, abs_le]
  unfold m at hl hu
  constructor <;> linarith

theorem h_mem : hB.Mem h := by
  simpa [hB,h] using RB.mem_ofFrac 17 (q := 50) (by decide)
theorem H_mem : HB₀.Mem H := by
  simpa [HB₀,H] using RB.mem_ofFrac 27 (q := 50) (by decide)
theorem kappa_mem : kappaB.Mem κ := by
  simpa [kappaB,κ] using RB.mem_divNat (k := 36) (by decide) mem_piR

theorem inv_mem {a : RB} {x : ℝ} (ha : a.Mem x) (hx : 1/10 ≤ x) : (invB a).Mem x⁻¹ := by
  unfold invB
  split
  · exact RB.mem_inv ha ‹_›
  · have hp : 0 < x := by linarith
    have hu : x⁻¹ ≤ 10 := by rw [← one_div, div_le_iff₀ hp]; linarith
    simp only [RB.Mem, Int.cast_zero, sub_zero, abs_of_pos (by positivity : 0 < x⁻¹ * 2^128),
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right hu (by positivity)

theorem betaInv_mem : betaInvB.Mem beta⁻¹ := RB.mem_inv beta_mem (by decide +kernel)

theorem ci_mem (n : ℤ) : (ci n).Mem n := by
  simpa [ci] using CB.mem_ofRB (RB.mem_ofInt n)

theorem ic_mem : ic.Mem Complex.I := by simpa [ic] using CB.mem_mulI CB.mem_one
theorem cpi_mem : cpi.Mem π := CB.mem_ofRB mem_piR

theorem pow_mem {z : CB} {x : ℂ} (hz : z.Mem x) (k : ℕ) : (powC z k).Mem (x^k) := by
  induction k with
  | zero => rw [pow_zero]; exact CB.mem_one
  | succ k ih => rw [pow_succ]; exact CB.mem_mul ih hz

theorem sum_mem {ι : Type} [Fintype ι] {a : ι → CB} {z : ι → ℂ}
    (h : ∀ i, (a i).Mem (z i)) : (sumC a).Mem (∑ i, z i) := by
  unfold CB.Mem sumC
  simp only [Int.cast_sum, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => h i))

theorem phase_mem {U T : RB} {u t : ℝ} (hu : U.Mem u) (ht : T.Mem t) :
    (phaseB U T).Mem (phase u t) :=
  mem_cbexp (CB.mem_mul (CB.mem_mul (CB.mem_mul cpi_mem ic_mem)
    (CB.mem_ofRB hu)) (CB.mem_ofRB ht))

theorem omega_mem : omegaB.Mem Pole.w := by
  have hu : (RB.ofFrac 1 18).Mem (1/18) := by
    simpa using RB.mem_ofFrac 1 (q := 18) (by decide)
  have ht : (RB.ofInt 1).Mem 1 := by simpa using RB.mem_ofInt 1
  exact pow_mem (phase_mem hu ht) 6

theorem a_mem (k : Fin 16) : (aB k).Mem (periodicExpansion.a k) :=
  CB.mem_add (ci_mem _) (CB.mem_mulInt _ omega_mem)

theorem u_mem (k : ℕ) : (uB k).Mem ((k:ℝ)/18) := by
  simpa [uB] using RB.mem_ofFrac (k:ℤ) (q := 18) (by decide)

theorem shifted_mem (k : Fin 16) {N : RB} {n : ℝ} (hn : N.Mem n) :
    (shiftB k N).Mem (shifted k n) :=
  CB.mem_mul (a_mem k) (phase_mem (u_mem _) hn)

theorem lam_mem {B Y : RB} {b y : ℝ} (hb : B.Mem b) (hy : Y.Mem y)
    (hlo : 17/50 ≤ b) :
    (lamB B Y).Mem ((beta:ℂ) * (b - (y:ℂ)*Complex.I))⁻¹ := by
  have hd : 1/10 ≤ b*b + y*y := by nlinarith [sq_nonneg y]
  have hden : ((b:ℂ)*b + (y:ℂ)*y) ≠ 0 := by
    exact_mod_cast (show b*b + y*y ≠ 0 by linarith)
  have hb₀ : (beta:ℂ) ≠ 0 := by exact_mod_cast beta_pos.ne'
  have hd₀ : (b:ℂ) - (y:ℂ)*Complex.I ≠ 0 := by
    intro he
    have : b = 0 := by simpa [Complex.mul_re] using congrArg Complex.re he
    linarith
  have hv := inv_mem (RB.mem_add (RB.mem_mul hb hb) (RB.mem_mul hy hy)) hd
  have ha := CB.mem_mulRB (RB.mem_mul betaInv_mem hv) (CB.mem_mk2 hb hy)
  push_cast at ha
  have he : ((beta:ℂ) * (b - (y:ℂ)*Complex.I))⁻¹ =
      (beta:ℂ)⁻¹ * ((b:ℂ)*b + (y:ℂ)*y)⁻¹ * ((b:ℂ) + y*Complex.I) := by
    rw [mul_inv, mul_assoc]
    congr 1
    rw [inv_eq_iff_eq_inv, inv_mul_eq_div, inv_div, eq_div_iff]
    · linear_combination - (y:ℂ)^2 * Complex.I_mul_I
    · intro hz
      have : b = 0 := by simpa [Complex.mul_re] using congrArg Complex.re hz
      linarith
  rw [he]
  exact ha

theorem rate_mem {a : CB} {z : ℂ} (ha : a.Mem z) : (rateB a).Mem (rate z) := by
  rw [rate,div_eq_mul_inv,mul_comm z, ← Complex.ofReal_inv]
  exact CB.mem_mulRB mem_piR (CB.mem_sub (CB.mem_ofRB h_mem) (CB.mem_mulRB betaInv_mem ha))

theorem wave_mem {Z A : CB} {z a : ℂ} {T : RB} {t : ℝ} (hz : Z.Mem z)
    (ha : A.Mem a) (k : ℕ) (ht : T.Mem t) :
    (waveB Z A k T).Mem ((rate z)^k * a * Complex.exp (rate z * t)) :=
  CB.mem_mul (CB.mem_mul (pow_mem (rate_mem hz) _) ha)
    (mem_cbexp (CB.mem_mul (rate_mem hz) (CB.mem_ofRB ht)))

end TriangularVortexLattices.ExactCertificates.Bounds
