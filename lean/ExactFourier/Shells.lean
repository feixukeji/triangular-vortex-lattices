import ExactFourier.Basis
import Vortex.Model
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The shell condition modulo a divisor of the magnetic flux

Use two positive modes with independent residues. Translating one by a
central mode shows that the polarized product multiplied by the flux is
integral. Its discriminant and the norm of every other positive mode imply
that the residues lie on the union of the two lines. When the prime is two,
the discriminant modulo eight rules out a pair of independent residues.
-/

open SQ SQ.Torus
open scoped Real ComplexConjugate

namespace Vortex
noncomputable section

set_option maxHeartbeats 1000000

variable {T : Torus}

def IntegralShells (u : State T) : Prop :=
  ∀ k, 0 < q u k → ∃ n : ℤ, triBeta * sk T k = (n : ℝ)

private lemma norm_form (a b : ℝ) (x y : ℂ) :
    triBeta * ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 =
      a ^ 2 * (triBeta * ‖x‖ ^ 2) + b ^ 2 * (triBeta * ‖y‖ ^ 2) +
      a * b * (2 * triBeta * dot x y) := by
  simp [Complex.sq_norm, Complex.normSq_apply, dot]
  ring

private lemma gram_form (x y : ℂ) :
    (2 * triBeta * dot x y) ^ 2 + 3 * crs x y ^ 2 =
      4 * (triBeta * ‖x‖ ^ 2) * (triBeta * ‖y‖ ^ 2) := by
  have hid : dot x y ^ 2 + crs x y ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, dot, crs]
    ring
  calc
    _ = 3 * (dot x y ^ 2 + crs x y ^ 2) := by rw [mul_pow, mul_pow, triBeta_sq]; ring
    _ = 4 * triBeta ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by rw [triBeta_sq, hid]; ring
    _ = _ := by ring

private lemma ak_det (T : Torus) (k l m : Label) :
    (det2 k l : ℂ) * T.ak m =
      (det2 m l : ℂ) * T.ak k + (det2 k m : ℂ) * T.ak l := by
  simp only [det2, ak, lat, clat]
  push_cast
  ring

/-- The polarized product multiplied by the flux is an integer. The same
integer controls the determinant with every other mode in the support. -/
private theorem shell_discriminant {u : State T} (h : IntegralShells u)
    {k l : Label} (hk : 0 < q u k) (hl : 0 < q u l) :
    ∃ d a : ℤ, d ^ 2 + 3 * det2 k l ^ 2 = 4 * (T.N : ℤ) ^ 2 * a ∧
      ∀ m, 0 < q u m → (T.N : ℤ) ∣ d * (det2 m l * det2 k m) := by
  obtain ⟨n,hn⟩ := h k hk
  obtain ⟨r,hr⟩ := h l hl
  obtain ⟨s,hs⟩ := h (k + (T.N : ℤ) • l) (hk.trans_eq (q_period u k l).symm)
  unfold sk at hn hr hs
  let d := s - n - (T.N : ℤ) ^ 2 * r
  have hd : (d : ℝ) = T.N * (2 * triBeta * dot (T.ak k) (T.ak l)) := by
    have hh := norm_form 1 T.N (T.ak k) (T.ak l)
    have hw : (T.N : ℂ) * T.ak l = T.lat l := by rw [ak, mul_div_cancel₀ _ T.N_ne]
    rw [Complex.ofReal_one, one_mul, Complex.ofReal_natCast, hw, hn, hr] at hh
    rw [ak_add, ak_smul_N] at hs
    unfold d
    push_cast
    linear_combination hh - hs
  refine ⟨d, n * r, ?_, fun m hm => ?_⟩
  · have hg := gram_form (T.ak k) (T.ak l)
    rw [crs_ak, hn, hr] at hg
    have he : (d : ℝ) ^ 2 + 3 * (det2 k l : ℝ) ^ 2 =
        4 * (T.N : ℝ) ^ 2 * (n * (r : ℝ)) := by
      rw [hd]
      have hN := T.N_neR
      field_simp at hg
      linear_combination hg
    exact_mod_cast he
  · obtain ⟨t,ht⟩ := h _ hm
    unfold sk at ht
    refine ⟨det2 k l ^ 2 * t - det2 m l ^ 2 * n - det2 k m ^ 2 * r, ?_⟩
    have hh := norm_form (det2 m l) (det2 k m) (T.ak k) (T.ak l)
    rw [Complex.ofReal_intCast, Complex.ofReal_intCast, ← ak_det, norm_mul, mul_pow,
      show ‖(det2 k l : ℂ)‖ ^ 2 = (det2 k l : ℝ) ^ 2 by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs], hn, hr] at hh
    have he : (d : ℝ) * ((det2 m l : ℝ) * det2 k m) = T.N *
        ((det2 k l : ℝ) ^ 2 * t - (det2 m l : ℝ) ^ 2 * n - (det2 k m : ℝ) ^ 2 * r) := by
      rw [hd]
      linear_combination -(T.N : ℝ) * hh + (T.N : ℝ) * (det2 k l : ℝ) ^ 2 * ht
    exact_mod_cast he

private lemma odd_sq_mod_eight (a : ℤ) (h : ¬ 2 ∣ a) : ∃ b : ℤ, a ^ 2 = 1 + 8 * b := by
  have he : a = 4 * (a / 4) + 1 ∨ a = 4 * (a / 4) + 3 := by omega
  rcases he with he | he
  · exact ⟨2 * (a / 4) ^ 2 + a / 4, by rw [congrArg (fun x : ℤ => x ^ 2) he]; ring⟩
  · exact ⟨2 * (a / 4) ^ 2 + 3 * (a / 4) + 1, by rw [congrArg (fun x : ℤ => x ^ 2) he]; ring⟩

private lemma split_prime {p : ℕ} (hp : p.Prime) {d a D N : ℤ}
    (hN : (p : ℤ) ∣ N) (hD : ¬ (p : ℤ) ∣ D)
    (hd : d ^ 2 + 3 * D ^ 2 = 4 * N ^ 2 * a) :
    ¬ (p : ℤ) ∣ d ∧ ¬ (p : ℤ) ∣ 2 := by
  obtain ⟨M, hM⟩ := hN
  have hcop := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hD
  have hd' : ¬ (p : ℤ) ∣ d := by
    rintro ⟨e,he⟩
    have h3 : (p : ℤ) ^ 2 ∣ 3 := by
      apply (show IsCoprime ((p : ℤ) ^ 2) (D ^ 2) from hcop.pow_left.pow_right).dvd_of_dvd_mul_right
      refine ⟨4 * M ^ 2 * a - e ^ 2, ?_⟩
      rw [he, hM] at hd
      linear_combination hd
    have hs := Int.le_of_dvd (by norm_num : (0 : ℤ) < 3) h3
    have hh : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  refine ⟨hd', fun h2 => ?_⟩
  have hh := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) h2
  have hp2 : (p : ℤ) = 2 := by have := hp.two_le; omega
  rw [hp2] at hD hd' hM
  obtain ⟨i,hi⟩ := odd_sq_mod_eight _ hD
  obtain ⟨j,hj⟩ := odd_sq_mod_eight _ hd'
  have he : 4 = 8 * (2 * M ^ 2 * a - j - 3 * i) := by
    rw [hM, hi, hj] at hd
    linear_combination hd
  omega

/-- Two independent support vectors modulo a prime determine all the allowed lines. -/
theorem IntegralShells.two_lines {u : State T} (h : IntegralShells u)
    {p : ℕ} (hp : p.Prime) (hN : p ∣ T.N) {k l : Label}
    (hk : 0 < q u k) (hl : 0 < q u l) (he : ¬ (p : ℤ) ∣ det2 k l) :
    (¬ (p : ℤ) ∣ 2) ∧
      ∀ m, 0 < q u m → (p : ℤ) ∣ det2 m k ∨ (p : ℤ) ∣ det2 m l := by
  obtain ⟨d,a,hd,hp'⟩ := shell_discriminant h hk hl
  have hN' : (p : ℤ) ∣ T.N := by exact_mod_cast hN
  obtain ⟨hpd,h2⟩ := split_prime hp hN' he hd
  refine ⟨h2, fun m hm => ?_⟩
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hx := (hpr.dvd_or_dvd (hN'.trans (hp' _ hm))).resolve_left hpd
  rcases hpr.dvd_or_dvd hx with hm | hm
  · exact Or.inr hm
  · exact Or.inl (by rw [show det2 m k = -det2 k m by unfold det2; ring, dvd_neg]; exact hm)

end
end Vortex
