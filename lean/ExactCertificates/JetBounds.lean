module

public import ExactCertificates.NodeJets
public import ExactCertificates.LargeTail

/-!
# Jet coordinates and their norms

Relate the two derivative coordinates at each positive node to the actual
infinite large-K series. The estimate includes the exponential rescaling
at core nodes and the cross term involving the third derivative of P.
-/

@[expose] public section
namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open Real

def coreNodes : Finset ℤ := {1,3,4,7,9,12,13,16,19,21}

def jetRate (n : ℤ) := if n ∈ coreNodes then π * (27 / 50 - 17 / 50) else 0

def jetShift (n : ℤ) :=
  jetRate n - iteratedDeriv 3 periodicProduct n / (6 * nodeQ (n % 36))

def nodeJet (n : ℤ) (v w : ℝ) : ℝ × ℝ :=
  let a := exp (jetRate n * n) / nodeQ (n % 36)
  (a*v, a*(w + jetShift n * v))

def jetNorm (n : ℤ) (v w : ℝ) :=
  |(nodeJet n v w).1| + |(nodeJet n v w).2|

theorem jetRate_bounds (n : ℤ) : 0 ≤ jetRate n ∧ jetRate n ≤ 1 := by
  unfold jetRate
  split <;> constructor <;> linarith [pi_gt_d4, pi_lt_d4]

theorem jetShift_bound {n : ℤ} (hn : n % 36 ∈ residues) : |jetShift n| ≤ 4 := by
  have hr := jetRate_bounds n
  unfold jetShift
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hr.1]
  linarith only [hr.2, (periodicProduct_jets hn).2.2.2.2]

theorem jetNorm_nonneg (n : ℤ) (v w : ℝ) : 0 ≤ jetNorm n v w := by
  unfold jetNorm
  positivity

theorem jetNorm_bound {n : ℤ} (hn : n ∈ nodes) (v w : ℝ) :
    jetNorm n v w ≤ 42 * exp n * max |v| |w| := by
  have hn' : (0:ℝ) ≤ n := by exact_mod_cast hn.1.le
  have hq := nodeQ_lower hn.2
  have hq' : 0 < nodeQ (n%36) := by linarith
  have h₁ : exp (jetRate n * n) ≤ exp n :=
    exp_le_exp.mpr (mul_le_of_le_one_left hn' (jetRate_bounds n).2)
  have h₂ : exp (jetRate n * n) / nodeQ (n%36) ≤ 7 * exp n := by
    rw [div_le_iff₀ hq']
    nlinarith [mul_le_mul_of_nonneg_left hq.le (exp_pos n).le]
  have h₃ : |v| + |w + jetShift n * v| ≤ 6 * max |v| |w| := by
    have h := abs_add_le w (jetShift n * v)
    rw [abs_mul] at h
    linarith only [h, mul_le_mul_of_nonneg_right (jetShift_bound hn.2) (abs_nonneg v),
      le_max_left |v| |w|, le_max_right |v| |w|]
  unfold jetNorm nodeJet
  dsimp only
  rw [abs_mul, abs_mul _ (w + _), abs_of_pos (by positivity :
    0 < exp (jetRate n * n) / nodeQ (n%36)), ← mul_add]
  exact (mul_le_mul h₂ h₃ (by positivity) (by positivity)).trans (by ring_nf; exact le_rfl)

/-- The series indexes n = 3, 4, ... and skips nonnodes. -/
def higherJet (s d c : ℝ) (k : ℕ) :=
  if ((k:ℤ)+3) % 36 ∈ residues then
    jetNorm (k+3) (largeProfile s d c (k+2)) (deriv (largeProfile s d c) (k+2))
  else 0

theorem higherJet_bound (s d c : ℝ) (k : ℕ) :
    0 ≤ higherJet s d c k ∧ higherJet s d c k ≤ remoteJet s d c k := by
  unfold higherJet remoteJet
  split
  next h =>
    refine ⟨jetNorm_nonneg _ _ _, ?_⟩
    have hn : (k:ℤ)+3 ∈ nodes := ⟨by omega, h⟩
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] using
      jetNorm_bound hn (largeProfile s d c (k+2)) (deriv (largeProfile s d c) (k+2))
  next => exact ⟨le_rfl, by positivity⟩

theorem higherJet_sum {s d c : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : 31 < d)
    (hc : -1 ≤ c) (hc' : c ≤ 4) :
    Summable (higherJet s d c) ∧
    1380000 * 40145 * (∑' n : ℕ, higherJet s d c n) < 1/10^8 := by
  obtain ⟨h₁,h₂⟩ := remoteJet_sum hs hs' hd hc hc'
  have hb (n : ℕ) := (higherJet_bound s d c n).2
  have h := h₁.of_nonneg_of_le (fun n => (higherJet_bound s d c n).1) hb
  exact ⟨h, (mul_le_mul_of_nonneg_left (h.tsum_le_tsum hb h₁) (by norm_num)).trans_lt h₂⟩

end
end TriangularVortexLattices.ExactCertificates
