import SQ.A.Torus
import ExactFourier.Basis
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Topology.CompactOpen

/-!
# Statements of the five theorems

Xulei Sun, Ruiyang Hu, Yiyang Lu and Kehan Wang, *Triangular vortex
lattices minimize the energy of dipolar and multicomponent condensates*.

The two local imports provide the magnetic phase spaces and the reference
cell. A radial profile takes **squared radius** as argument.
The proofs of the five propositions are in `Main.lean`.
-/

noncomputable section
open SQ SQ.Torus Set Filter MeasureTheory
open scoped Real Topology Pointwise Classical ComplexConjugate

namespace Vortex.Statement

variable {T : Torus} {K : ℕ}

/-! ## Cells and fields

`T.ω` is an oriented real basis of the complex plane with area `T.N`, a
positive integer. `Sp p` consists of the fields `f z * exp (-π|z|²/2)` with
entire `f` and `magTrans (T.lat k) u = p.χ k • u` for each integer pair `k`.
The norm squared is the cell average of the density. Each component chooses
its own cocycle `p`. The torus and the cocycle can vary in the minimization.
-/

abbrev Label := Fin 2 → ℤ
def State (T : Torus) := Σ p : T.Phase, {u : Sp p // ‖u‖ = 1}
def State.phase (u : State T) := u.1
def State.u (u : State T) : Sp u.phase := u.2.1
def State.mk (p : T.Phase) (u : Sp p) (hu : ‖u‖ = 1) : State T := ⟨p,u,hu⟩

def Admissible (T : Torus) (u : ℂ → ℂ) : Prop :=
  Differentiable ℂ (fun z => u z * Real.exp (π * ‖z‖ ^ 2 / 2)) ∧
  (∀ k : Label, ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ z, magTrans (T.lat k) u z = d * u z) ∧
  cellAvg T.ω (fun z => ‖u z‖ ^ 2) = 1

def β := Real.sqrt 3 / 2
def square := unitTorus 1 Complex.I (by simp [crs])

/-- Rotate the basis β⁻¹ᐟ² (1, 1/2 + iβ) by a unit complex number. -/
def rotated (r : ℂ) (hr : ‖r‖ = 1) : Torus :=
  unitTorus (r * triTorus.ω 0) (r * triTorus.ω 1) (by
    have h : conj r * r = 1 := by rw [Complex.conj_mul',hr]; simp
    rw [crs,map_mul,mul_mul_mul_comm,h,one_mul]
    change crs (triBasis 0) (triBasis 1) = 1
    rw [triBasis_zero,triBasis_one,triArea])

def contained (T S : Torus) := ∀ k, ∃ j, T.lat k = S.lat j
def compatible (T : Torus) : Prop :=
  ∃ (r : ℂ) (hr : ‖r‖ = 1), contained T (rotated r hr)
def triangle (u : State T) : Prop :=
  ∃ (r : ℂ) (hr : ‖r‖ = 1) (c : ℂ),
    (∀ z, u.u.fn z = 0 ↔ ∃ k, z = c + (rotated r hr).lat k) ∧
    ∀ k, deriv (hf u.u.fn) (c + (rotated r hr).lat k) ≠ 0
def orbit (u : State T) (t : State triTorus) : Prop :=
  ∃ r x d : ℂ, ‖r‖ = 1 ∧ ‖d‖ = 1 ∧
    (fun z => u.u.fn (r*z)) = d • magTrans x t.u.fn

/-! ## Energy, measures and thresholds

`freq T k = -i (T.lat k)/T.N` enumerates the reciprocal lattice.
`rhoHat` averages `‖u‖²` times the negative Fourier phase over the cell.
`G σ x = exp (-π σ x)` and `theta` sums a radial profile over the labelled cell.
-/

def freq (T : Torus) (k : Label) := -Complex.I * T.ak k
def sk (T : Torus) (k : Label) := ‖T.ak k‖^2
def density (u : State T) (z : ℂ) := ‖u.u.fn z‖^2
def rhoHat (u : State T) (k : Label) :=
  T.avg fun z => (density u z : ℂ) * Complex.exp (-(2*π*Complex.I*(conj (freq T k) * z).re))
def G (σ x : ℝ) := Real.exp (-(π*σ*x))
def theta (T : Torus) (P : ℝ → ℝ) := ∑' k : Label, P (sk T k)
def erfcx (x : ℝ) :=
  2 / √π * ∫ y in Ioi (0:ℝ), Real.exp (-(y^2) - 2*x*y)
def multiplier (a r : ℝ) := r * erfcx (a*r)
def weight (a b x : ℝ) := (1-b*multiplier a (√x)) * G 1 x
def E (a b : ℝ) (u : State T) :=
  ∑' k : Label, (1-b*multiplier a ‖freq T k‖) * ‖rhoHat u k‖^2
def energies (a b : ℝ) : Set ℝ := {e | ∃ (T : Torus) (u : State T), E a b u = e}
def Θ (a b : ℝ) := theta triTorus (weight a b)
def Δ (f : ℝ → ℝ) := theta square f - theta triTorus f
def radius (d : ℝ) := √(d / β)
def s (z : ℝ) := z/(1+z)
def measureDensity (a d z : ℝ) :=
  radius d * Real.exp (-((a * radius d)^2) * z) / (π * √z * (1+z))
def M (a d : ℝ) (j : ℕ) :=
  ∫ z in Ioi (0:ℝ), s z ^ j * measureDensity a d z
def v := β/(2*π)
def poly (t : ℝ) := 73/400 + 17/250*t + 3/125*t^2 + 3/250*t^3
def comparison (t : ℝ) := 1-t+v*t-t*(1-t)*poly t
def B₁ (a : ℝ) := (∫ z in Ioi (0:ℝ), comparison (s z) * measureDensity a 1 z)⁻¹
def B₂ (a : ℝ) := Δ (G 1) / Δ (fun x => multiplier a (√x) * G 1 x)
def Bc (a : ℝ) :=
  (2 * ∫ z : Plane, multiplier a ‖z‖ * Real.exp (-(2*π)*‖z‖^2))⁻¹

def Ground (a b : ℝ) : Prop :=
  (∀ (S : Torus) (u : State S), Θ a b ≤ E a b u ∧
    (E a b u = Θ a b ↔ triangle u) ∧
    ∀ t : State triTorus, E a b u = Θ a b ↔ orbit u t) ∧
  ∀ (S : Torus) (p : S.Phase),
    (∃ (u : Sp p) (hu : ‖u‖ = 1), E a b (State.mk p u hu) = Θ a b) ↔ compatible S

/-- Theorem 1: triangular ground states, square crossing, and collapse. -/
def Main : Prop :=
  ∀ a : ℝ, 0 ≤ a →
  0 < B₁ a ∧ 0 < B₂ a ∧ 0 < Bc a ∧
  B₁ a = (M a 1 0 - (1-v)*M a 1 1 -
    (73/400*(M a 1 1-M a 1 2) + 17/250*(M a 1 2-M a 1 3) +
      3/125*(M a 1 3-M a 1 4) + 3/250*(M a 1 4-M a 1 5)))⁻¹ ∧
  (∀ b, b ≤ B₁ a → Ground a b) ∧
  (∀ (u : State square) (b : ℝ), (E a b u = Θ a b ↔ b = B₂ a) ∧
    (E a b u < Θ a b ↔ B₂ a < b) ∧ (Θ a b < E a b u ↔ b < B₂ a)) ∧
  0 < 1 - B₁ a/B₂ a ∧ 1 - B₁ a/B₂ a < 0.0165 ∧
  (∀ b, BddBelow (energies a b) ↔ b ≤ Bc a) ∧
  IsGLB (energies a (Bc a)) 0 ∧ 0 ∉ energies a (Bc a) ∧ Bc 0 = 2*√2

def coupling (a aS d : ℝ) := 3 * √π * a * d / (aS + 2*d)
def boundary (a B : ℝ) := 3 * √π * a / B - 2

/-- Theorem 2, in units of the positive zero-momentum multiplier. -/
def Physical : Prop :=
  ∃ a₁ a₂ : ℝ,
  (∀ x : ℝ, 0 < x → (B₁ x = 3*√π/2*x ↔ x = a₁) ∧ (B₂ x = 3*√π/2*x ↔ x = a₂)) ∧
  (1.06261551 < a₁ ∧ a₁ < 1.06261558 ∧
    0.59951660 < a₁ / √π ∧ a₁ / √π < 0.59951664) ∧
  (1.08444386 < a₂ ∧ a₂ < 1.08444393 ∧
    0.61183193 < a₂ / √π ∧ a₂ / √π < 0.61183197) ∧
  ∀ a aS d : ℝ, 0 ≤ a → 0 < aS + 2*d →
    let b := coupling a aS d
    (d ≤ 0 → Ground a b) ∧
    (0 < d →
      (boundary a (B₁ a) ≤ aS/d → Ground a b) ∧
      (∀ u : State square, (E a b u < Θ a b ↔ aS/d < boundary a (B₂ a)) ∧
        (E a b u = Θ a b ↔ aS/d = boundary a (B₂ a))) ∧
      (BddBelow (energies a b) ↔ boundary a (Bc a) ≤ aS/d) ∧
      (aS = 0 → a₂ < a → ∀ u : State square, E a b u < Θ a b)) ∧
    (0 ≤ aS → a ≤ a₁ → Ground a b) ∧
    (∀ ℓz ℓB : ℝ, 0 ≤ ℓz → 0 < ℓB → a = √π * ℓz / ℓB →
      0 ≤ aS → ℓz / ℓB ≤ 0.5995 → Ground a b)

/-! ## Stability

`q` is the squared modulus of the magnetic translation overlap.
The unit circle parametrizes inverse rotations. The topology on continuous
maps is uniform convergence on compact sets.
-/

def amplitude (u v : State T) (x : ℂ) : ℂ :=
  T.avg (fun z => conj (v.u.fn z) * magTrans x u.u.fn z)
def A (u : State T) (k : Label) := amplitude u u (T.ak k)
def q (u : State T) (k : Label) := ‖A u k‖^2
def spectrum (u : State T) (f : ℝ → ℝ) := ∑' k, f (sk T k) * q u k
def shells : Set ℤ := {n | 0 < n ∧ ∃ i j : ℤ, i^2+i*j+j^2 = n}
def L (a b : ℝ) := B₁ a * (M a 1 1 - M a 1 2) + (B₁ a - b) * M a 1 0
def W (x : ℝ) :=
  if x = 0 then 0 else
    Real.exp (-(π*(17/50)+1)*(β*x)) / (1+β*x) *
      Metric.infDist (β⁻¹ • (β*x)) (β⁻¹ • ((Int.cast : ℤ → ℝ) '' shells)) ^ 2
def gap (u : State T) := ∑' k : Label, W (sk T k) * q u k
def corr (u : State T) (y : ℂ) := cellAvg T.ω (fun z => density u z * density u (z+y))

/-- Theorem 3, including fixed parameters and variable cells and phases. -/
def Stability : Prop :=
  ∀ a b : ℝ, 0 ≤ a → b ≤ B₁ a →
  0 < L a b ∧
  (∀ (S : Torus) (u : State S),
    5/10^7 * L a b * gap u ≤ E a b u - Θ a b ∧
    5/10^7 * gap u ≤ spectrum u (G 1) - theta triTorus (G 1) ∧
    let f := fun x => multiplier a (√x) * G 1 x
    5/10^7 * M a 1 0 * gap u ≤ spectrum u f - theta triTorus f) ∧
  ∀ (S : ℕ → Torus) (u : ∀ n, State (S n)),
    Tendsto (fun n => E a b (u n) - Θ a b) atTop (𝓝 0) →
    ∃ c : ℕ → C(ℂ,ℝ), (∀ n, (c n : ℂ → ℝ) = corr (u n)) ∧
      IsCompact (closure (range c)) ∧
      ∀ (t : State triTorus) (f : C(ℂ,ℝ)), MapClusterPt f atTop c →
        ∃ η : ProbabilityMeasure Circle, ∀ y,
          f y = ∫ r, corr t ((r : ℂ) * y) ∂(η : Measure Circle)

/-! ## Several components -/

def EK (a b α : ℝ) (X : Fin K → State T) :=
  ∑' k : Label, weight a b (sk T k) *
    ((1-α)*(∑ i, q (X i) k) + α*‖∑ i, A (X i) k‖^2)
def values (K : ℕ) (a b α : ℝ) : Set ℝ :=
  {e | ∃ (T : Torus) (X : Fin K → State T), EK a b α X = e}
def Bminus (a : ℝ) (K : ℕ) := -20/M a K 0
def Bplus (a : ℝ) (K : ℕ) := 1/(M a K 0 + M a K 1/4)
def inter (K : ℕ) (a b α : ℝ) :=
  (1-α)*K*Θ a b + α*(K:ℝ)^2*theta triTorus (fun x => weight a b (K*x))

/-- The `K` distinct shifts represent every coset of the finer triangular
lattice modulo the original lattice. The ordering and phases are arbitrary. -/
def Interlaced (X : Fin K → State T) : Prop :=
  ∃ (r : ℂ) (hr : ‖r‖ = 1) (a : Label) (d : Fin K → ℂ) (u : State T),
    let S := rotated r hr
    let η : ℂ := a 0 + (a 1 : ℂ) * triTau
    (contained T S ∧ QuasiPeriodic S.ω u.u.fn) ∧
    (0 < K ∧ a 0 ^ 2 + a 0 * a 1 + a 1 ^ 2 = (K:ℤ) ∧
      (∀ i, ∃ j, conj η * d i = S.lat j) ∧
      (∀ i l, (∃ j, d i - d l = S.lat j) → i = l)) ∧
    ∀ i, ∃ c : ℂ, ‖c‖ = 1 ∧ (X i).u.fn = c • magTrans (d i) u.u.fn

/-- The translation `x` is the quarter-turn of a frequency in the shifted
reciprocal coset. This formulation needs no choice of coset representative. -/
def shift (u v : State T) (x : ℂ) : Prop :=
  ∀ m, v.phase.χ m = u.phase.χ m *
    Complex.exp (2*π*Complex.I*(crs (T.lat m) x : ℂ))

def spectral (α : ℝ) (X : Fin K → State T) : Prop :=
  (α < 1 → ∀ i, triangle (X i)) ∧
  (0 < α →
    (∀ i j, i ≠ j → (X i).phase.χ = (X j).phase.χ →
      T.avg (fun z => conj ((X j).u.fn z) * (X i).u.fn z) = 0) ∧
    (∀ k : Label, k ≠ 0 → (∑ i, A (X i) k) ≠ 0 →
      ∃ n ∈ shells, β * (sk T k / (K:ℝ)) = (n:ℝ)) ∧
    ∀ i j x, shift (X i) (X j) x → x ≠ 0 → amplitude (X i) (X j) x ≠ 0 →
      ∃ n ∈ shells, β * ((K:ℝ) * ‖x‖^2) = (n:ℝ))

/-- Theorem 4: repulsive window, endpoints and contact counterexample. -/
def Rep : Prop :=
  ∀ K : ℕ, 1 < K → (∃ k l : ℤ, (K:ℤ) = k^2+k*l+l^2) → ∀ a : ℝ, 0 ≤ a →
  (∀ b α : ℝ, Bminus a K ≤ b → b ≤ Bplus a K → 0 ≤ α → α ≤ 1 →
    IsLeast (values K a b α) (inter K a b α) ∧
    (∀ (S : Torus) (X : Fin K → State S), EK a b α X = inter K a b α ↔ spectral α X) ∧
    (∀ (S : Torus) (X : Fin K → State S), Interlaced X → EK a b α X = inter K a b α) ∧
    ((K = 3 ∨ K = 4 ∨ K = 7) → 0 < α → α < 1 → ∀ (S : Torus) (X : Fin K → State S),
      EK a b α X = inter K a b α ↔ Interlaced X)) ∧
  (∀ b, b ≤ B₁ a → IsLeast (values K a b 0) (K*Θ a b) ∧
    ∀ (S : Torus) (X : Fin K → State S), EK a b 0 X = K*Θ a b ↔ ∀ i, triangle (X i)) ∧
  ∀ α, 1 < α → ∃ (S : Torus) (X : Fin K → State S), EK a 0 α X < inter K a 0 α

def αc (K : ℕ) := -1 / ((K:ℝ)-1)
def c (K : ℕ) (α : ℝ) := 1 + ((K:ℝ)-1)*α
def κ (K : ℕ) (α : ℝ) := min 1 (c K α / (((K:ℝ)-1)*|α|))
def cutoff (K : ℕ) (α : ℝ) := 9 + (1/3)*Real.log (1/κ K α)
def Batt (a : ℝ) (K : ℕ) (α : ℝ) := 1 / multiplier a (radius (cutoff K α))
def coincident (X : Fin K → State T) := ∀ i j, density (X i) = density (X j)

/-- Theorem 5: strict attraction, the critical endpoint and stronger attraction. -/
def Att : Prop :=
  ∀ K : ℕ, 1 < K → ∀ a : ℝ, 0 ≤ a →
  (∀ α, αc K < α → α < 0 →
    √π*a < Batt a K α ∧ Batt 0 K α = √(β / cutoff K α) ∧
    ∀ b, b ≤ Batt a K α →
      IsLeast (values K a b α) (K*c K α*Θ a b) ∧
      ∀ (S : Torus) (X : Fin K → State S), EK a b α X = K*c K α*Θ a b ↔
        (∀ i, triangle (X i)) ∧ coincident X) ∧
  (∀ b, b ≤ √π*a → IsLeast (values K a b (αc K)) 0 ∧
    ∀ (S : Torus) (X : Fin K → State S), EK a b (αc K) X = 0 ↔ coincident X) ∧
  (∀ b, √π*a < b → ∀ y : ℝ, ∃ (S : Torus) (X : Fin K → State S), EK a b (αc K) X < y) ∧
  ∀ α, α < αc K → ¬ BddBelow (values K a 0 α)

end Vortex.Statement
end
