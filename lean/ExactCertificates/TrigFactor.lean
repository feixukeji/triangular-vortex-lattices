import ExactCertificates.PoleIntegral
import ExactCertificates.NodeJets

/-!
# An exact polynomial factorization for the periodic product

Write z = exp(iπt/18), r = exp(iπ/18), and w = r⁶. The specified
residues contain a six-cycle, a three-cycle, two opposite pairs, and
two remaining points. Their monic polynomial therefore has coefficients
in the quadratic ring ℤ[w]. No numerical Fourier transform is needed.
-/

namespace TriangularVortexLattices.ExactCertificates
noncomputable section
open scoped Real ComplexConjugate
namespace Pole

def z (t : ℝ) := phase (1/18) t

def r := z 1
def w := r ^ 6

theorem z_nonzero (t : ℝ) : z t ≠ 0 := Complex.exp_ne_zero _

theorem z_nat (n : ℕ) : z n = r ^ n := by
  unfold r z phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_nat (k : ℕ) (t : ℝ) : phase (k/18) t = z t ^ k := by
  unfold z phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem z_conj_mul (t : ℝ) : conj (z t) * z t = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, z, norm_phase]
  norm_num

theorem r_pow18 : r ^ 18 = -1 := by
  rw [← z_nat, z, phase, ← Complex.exp_pi_mul_I]
  push_cast
  congr 1
  ring

theorem w_conj : conj w = 1-w := by
  have he : w = Complex.exp (((π/3:ℝ):ℂ)*Complex.I) := by
    rw [w, ← z_nat, z, phase]
    push_cast
    congr 1
    ring
  have hr : w.re = 1/2 := by
    rw [he, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
  have h := Complex.add_conj w
  rw [hr, show (2:ℝ)*(1/2) = 1 by norm_num, Complex.ofReal_one] at h
  exact eq_sub_of_add_eq' h

theorem w_sq : w ^ 2 = w - 1 := by
  have h : conj w * w = 1 := by rw [w, ← z_nat, z_conj_mul]
  rw [w_conj] at h
  linear_combination -h

private theorem factor_identity (t : ℝ) (j : ℤ) :
    ((2 * Real.sin (π / 36 * (t - j))) ^ 2 : ℝ) * (z t * z j) =
      -(z t - z j)^2 := by
  let x := π/36 * (t-j)
  have he : (((2 * Real.sin x)^2:ℝ):ℂ) = 2 - z (t-j) - z ((j:ℝ)-t) := by
    have h : (2 * Real.sin x)^2 = 2 - 2 * Real.cos (2*x) := by
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq x]
    have hp : z (t-j) = Complex.exp (((2*x:ℝ):ℂ)*Complex.I) := by
      unfold z phase x
      push_cast
      congr 1
      ring
    have hm : z ((j:ℝ)-t) = Complex.exp (-(((2*x:ℝ):ℂ)*Complex.I)) := by
      unfold z phase x
      push_cast
      congr 1
      ring
    rw [h, hp, hm, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    push_cast
    ring
  have hp := phase_add (1/18) j t
  have hm := phase_add (1/18) t j
  change z j * z (t-j) = z t at hp
  change z t * z ((j:ℝ)-t) = z j at hm
  rw [he]
  linear_combination -(z t)*hp - (z j)*hm

private theorem residue_nonneg (j : ℤ) (hj : j ∈ residues) : 0 ≤ j :=
  (by decide +kernel : ∀ i ∈ residues, 0 ≤ i) j hj

private theorem residue_z (j : ℤ) (hj : j ∈ residues) : z j = r ^ j.toNat := by
  rw [← z_nat, ← Int.cast_natCast, Int.toNat_of_nonneg (residue_nonneg j hj)]

private theorem residue_z_prod : (∏ j ∈ residues, z j) = 1 := by
  rw [Finset.prod_congr rfl residue_z, Finset.prod_pow_eq_pow_sum,
    show ∑ j ∈ residues, j.toNat = 216 by decide +kernel,
    show 216 = 18*12 by decide, pow_mul, r_pow18]
  norm_num

private theorem laurent_identity (t : ℝ) :
    (periodicProduct t : ℂ) * z t ^ 15 =
      -(∏ j ∈ residues, (z t - r ^ j.toNat)) ^ 2 := by
  have he := Finset.prod_congr (s₁ := residues) rfl (fun j _ => factor_identity t j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, residue_z_prod, mul_one, Finset.prod_const,
    show residues.card = 15 by decide +kernel] at he
  have hneg : (∏ j ∈ residues, -(z t - z j)^2) = -(∏ j ∈ residues, (z t - z j))^2 := by
    simp_rw [← neg_one_mul ((z t - z _)^2)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_pow,
      show residues.card = 15 by decide +kernel, show (-1:ℂ)^15 = -1 by norm_num, neg_one_mul]
  rw [hneg] at he
  rw [periodicProduct, Complex.ofReal_prod]
  have hj : (∏ j ∈ residues, (z t - z j)) =
      ∏ j ∈ residues, (z t - r ^ j.toNat) :=
    Finset.prod_congr rfl fun j h => by rw [residue_z j h]
  rw [hj] at he
  exact he


private def triple (x : ℂ) (j : ℕ) :=
  (x-r^j)*(x-r^(j+12))*(x-r^(j+24))

private theorem triple_eval (x : ℂ) (j : ℕ) : triple x j = x^3 - (r^j)^3 := by
  have h₁ : r^12 = w-1 := by rw [← w_sq, w, ← pow_mul]
  have h₂ : r^24 = -w := by
    rw [show 24 = 18+6 by decide, pow_add, r_pow18, neg_one_mul, w]
  rw [triple, pow_add, pow_add, h₁, h₂]
  linear_combination -(r^j)^2 * (x-r^j) * w_sq

private theorem six_eval (x : ℂ) : triple x 1 * triple x 7 = x^6 - w := by
  rw [triple_eval, triple_eval, ← pow_mul, ← pow_mul,
    show 7*3 = 3+18 by decide, pow_add, r_pow18, w]
  ring

private theorem pair_eval (x : ℂ) (j : ℕ) :
    (x-r^j)*(x-r^(j+18)) = x^2 - r^(j*2) := by
  rw [pow_add, r_pow18, pow_mul]
  ring

private theorem group_factors (x : ℂ) :
    (∏ j ∈ residues, (x-r ^ j.toNat)) =
    (triple x 1 * triple x 7) * triple x 4 *
    ((x-r^3)*(x-r^(3+18))) * ((x-r^9)*(x-r^(9+18))) * (x-r^0)*(x-r^12) := by
  norm_num [residues, triple]
  ac_rfl

/-- The degree-15 factor before squaring. -/
def monic (x : ℂ) :=
  (x^6 - w) * (x^3 - (w-1)) * (x^2-w) * (x^2+1) * (x-1) * (x-(w-1))

theorem product_monic (t : ℝ) : (periodicProduct t : ℂ) * z t ^ 15 = -(monic (z t))^2 := by
  have h : r^12 = w-1 := by rw [← w_sq, w, ← pow_mul]
  rw [laurent_identity, group_factors, six_eval, triple_eval, ← pow_mul, pair_eval,
    pair_eval, show 4*3 = 12 by decide, show 9*2 = 18 by decide, r_pow18,
    sub_neg_eq_add, h, pow_zero]
  rfl

end Pole

end
end TriangularVortexLattices.ExactCertificates
