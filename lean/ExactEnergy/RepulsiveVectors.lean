import ExactEnergy.RepulsiveRows

/-!
# Exact finite solution vectors in the common positive basis

Each row uses the two polynomial quotients at a finite node. The inverse
is independent of the parameter, so its action commutes with averaging.
-/

noncomputable section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical

namespace Vortex.Repulsive
namespace Rows
open Elimination

variable {z σ d a t : ℝ}

def polynomialPart (k : Profile) (d a σ : ℝ) (i : ℕ) :=
  base k d a i + (free k d σ i).wave σ

def nodeData (k : Profile) (d a σ : ℝ) (i : ℕ) (n : ℤ) :=
  let F := polynomialPart k d a σ i
  let R := r k d a
  let v := row k (valuePoly k n) i
  let w := row k (slopePoly k n) i
  nodeJet n (F n + R n * v) (deriv F n + (deriv R n * v - R n * w))

def rhs (k : Profile) (d a σ : ℝ) (i : ℕ) : Coeff FinIndex :=
  ⟨fun j => project (nodeData k d a σ i j.1) j.2, Memℓp.all _⟩

def x (I : FiniteInverse σ) (k : Profile) (d a : ℝ) (i : ℕ) := I.V (-rhs k d a σ i)

def correction (I : FiniteInverse σ) (k : Profile) (d a : ℝ) (i : ℕ) :=
  (free k d σ i).wave σ + wave σ (x I k d a i)

def q (I : FiniteInverse σ) (k : Profile) (d a : ℝ) (i : ℕ) (t : ℝ) :=
  base k d a i t + correction I k d a i t

def bilateralQ (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
    (k : Profile) (d a : ℝ) (i : ℕ) (t : ℝ) :=
  base k d a i t + half 1 (correction Im k d a i) (correction Ip k d a i) t

def dualQ (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1)
    (k : Profile) (d a : ℝ) (i : ℕ) :=
  half (-1) (correction Im k d a i) (correction Ip k d a i)

def meanFree (k : Profile) (z : ℝ) (f : ℕ → Free) : Free :=
  ⟨average k z (fun i => (f i).background),average k z (fun i => (f i).periodic),
   average k z (fun i => (f i).doublePole),average k z (fun i => (f i).simplePole)⟩

def meanCoeff (k : Profile) (z : ℝ) (f : ℕ → Coeff FinIndex) : Coeff FinIndex :=
  ∑ i ∈ Finset.range (degreeBound k + 1), basisWeight k z i • f i

def source (k : Profile) (d a z : ℝ) := Compact.mixed k (base k d a) (r k d a) z

theorem meanCoeff_apply (k : Profile) (z : ℝ) (f : ℕ → Coeff FinIndex) (j : FinIndex) :
    meanCoeff k z f j = average k z (fun i => f i j) := by
  rw [meanCoeff,lp.coeFn_sum,Finset.sum_apply]
  rfl

theorem meanFree_wave (k : Profile) (z σ t : ℝ) (f : ℕ → Free) :
    (meanFree k z f).wave σ t = average k z (fun i => (f i).wave σ t) := by
  simp only [meanFree,Free.wave,Pi.add_apply,average_add,average_right]

theorem meanCoeff_wave (k : Profile) (z σ t : ℝ) (f : ℕ → Coeff FinIndex) :
    wave σ (meanCoeff k z f) t = average k z (fun i => wave σ (f i) t) := by
  simp_rw [wave_eq_sum,meanCoeff_apply,average_sum,average_smul]

lemma base_nodes (k : Profile) (d a : ℝ) (i : ℕ) : AtPositiveNodes (base k d a i) := by
  intro n hn
  have hl := (Far.lag_jet (one_le_node hn)).smooth
  exact (show ContDiffAt ℝ 2 (fun t => a*Real.exp (-sigma d*t)) n by fun_prop).mul
    (contDiffAt_const.sub (contDiffAt_const.mul hl))

lemma r_smooth (k : Profile) (d a : ℝ) : ContDiff ℝ 2 (r k d a) := by
  cases k <;> unfold r Compact.numerator <;> dsimp only <;> fun_prop

lemma mean_deriv (k : Profile) (z : ℝ) (f : ℕ → ℝ → ℝ)
    (h : ∀ i, DifferentiableAt ℝ (f i) t) :
    HasDerivAt (fun u => average k z (fun i => f i u))
      (average k z (fun i => deriv (f i) t)) t :=
  HasDerivAt.fun_sum (fun i _ => (h i).hasDerivAt.const_mul _)

lemma node_averages (k : Profile) (d a σ : ℝ) {n : ℤ} (hn : n ∈ finiteNodes) (hz : 0 < z) :
    let F := source k d a z + (meanFree k z (free k d σ)).wave σ
    let G := polynomialPart k d a σ
    let R := r k d a
    F n = average k z (fun i => G i n + R n * row k (valuePoly k n) i) ∧
    HasDerivAt F (average k z (fun i => deriv (G i) n +
      (deriv R n * row k (valuePoly k n) i - R n * row k (slopePoly k n) i))) n := by
  intro F G R
  have hn' := ((mem_finiteNodes n).mp hn).1
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn'.1
  have he : F = fun t => average k z (fun i => G i t) + (1+z)*R t/(t+z) := by
    funext t
    simp only [F,source,Compact.mixed,Pi.add_apply,meanFree_wave,G,polynomialPart,average_add,R]
    ring
  have hd := mean_deriv k z G (t := n) (fun i =>
    ((base_nodes k d a i).add ((free k d σ i).signed σ).smooth).diff hn')
  have hp := ((r_smooth k d a).differentiable (by norm_num) n).hasDerivAt
  have hq := (hp.const_mul (1+z)).div ((hasDerivAt_id' (n:ℝ)).add_const z)
    (show (n:ℝ)+z ≠ 0 by positivity)
  obtain ⟨hv,hw⟩ := average_polys k hn hz
  rw [he]
  simp only [average_add,average_sub,average_smul,hv,hw]
  constructor
  · ring
  · apply (hd.add hq).congr_deriv
    dsimp only [R]
    field_simp

theorem mean_rhs (k : Profile) (d a σ : ℝ) (hz : 0 < z) :
    finiteRows (source k d a z + (meanFree k z (free k d σ)).wave σ) =
      meanCoeff k z (rhs k d a σ) := by
  apply lp.ext
  funext j
  obtain ⟨hv,hd⟩ := node_averages k d a σ j.1.property hz
  rw [meanCoeff_apply]
  change coordinate _ j.1 j.2 =
    average k z (fun i => project (nodeData k d a σ i j.1) j.2)
  unfold coordinate Pole.profileJet
  rw [hv,hd.deriv]
  cases j.2 <;> simp only [project,nodeData,nodeJet,average_smul,average_add,average_sub,
    Bool.false_eq_true,ite_false,ite_true]

theorem finiteSolution_eq (I : FiniteInverse σ) (k : Profile) (d a : ℝ) (hz : 0 < z) :
    finiteSolution I (source k d a z) (meanFree k z (free k d σ)) =
      meanCoeff k z (x I k d a) := by
  rw [finiteSolution,coefficients,mean_rhs k d a σ hz,meanCoeff,meanCoeff,← Finset.sum_neg_distrib,
    map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [x,map_neg,map_smul,map_neg,smul_neg])

end Rows
end Vortex.Repulsive
end
