import ExactFourier.Interlaced
import Mathlib.Algebra.Order.Round

/-! # Reciprocal lengths and the six shortest labels of a triangular subperiod -/
noncomputable section
open SQ SQ.Torus
open scoped Real ComplexConjugate Classical
namespace Vortex.Rigidity
set_option maxHeartbeats 1200000
variable {T : Torus} {s : ℝ}

def pt (T : Torus) (k : Label) := (Real.sqrt triBeta : ℂ) * T.ak k
def rad (T : Torus) (k : Label) := triBeta * sk T k
def Separated (T : Torus) (s : ℝ) := ∀ k : Label, k ≠ 0 → s ≤ √triBeta * ‖T.ak k‖

theorem pt_norm (T : Torus) (k : Label) : ‖pt T k‖ = √triBeta * ‖T.ak k‖ := by
  rw [pt,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem pt_sq (T : Torus) (k : Label) : ‖pt T k‖^2 = rad T k := by
  rw [pt_norm,mul_pow,Real.sq_sqrt triBeta_pos.le]
  rfl

theorem pt_inj (T : Torus) : Function.Injective (pt T) :=
  fun _ _ he => ak_inj T (mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr triBeta_pos).ne') he)

theorem ak_sub (T : Torus) (x y : Label) : T.ak (x-y) = T.ak x - T.ak y := by
  rw [sub_eq_add_neg,ak_add,ak,ak,ak,lat_neg,neg_div,sub_eq_add_neg]

theorem pt_sub (T : Torus) (x y : Label) : pt T (x-y) = pt T x - pt T y := by
  rw [pt,ak_sub,mul_sub]; rfl

theorem pt_add (T : Torus) (x y : Label) : pt T (x+y) = pt T x + pt T y := by
  rw [pt,ak_add,mul_add]; rfl

theorem pt_sep (h : Separated T s) {x y : Label} (hne : x ≠ y) :
    s ≤ ‖pt T x - pt T y‖ := by
  rw [← pt_sub,pt_norm]
  exact h _ (sub_ne_zero.mpr hne)

theorem rad_zero (T : Torus) : rad T 0 = 0 := by simp [rad,sk,ak_zero]

theorem rad_nonneg (T : Torus) (k : Label) : 0 ≤ rad T k := (pt_sq T k) ▸ sq_nonneg _

theorem rad_neg (T : Torus) (k : Label) : rad T (-k) = rad T k := by
  simp [rad,sk,ak,lat_neg]

private theorem periods_integral (hc : Compatible T) (k : Label) :
    ∃ n : ℤ, triBeta * ‖T.lat k‖^2 = n := by
  obtain ⟨r,hr,h⟩ := hc
  obtain ⟨j,hj⟩ := h k
  refine ⟨j 0 ^ 2 + j 0 * j 1 + j 1 ^ 2,?_⟩
  rw [hj,triRot_lat,norm_mul,hr,one_mul,norm_tri_lat_sq,mul_div_cancel₀ _ triBeta_pos.ne']
  push_cast
  rfl

/-- A shortest first vector among bases, followed by an integer shear. -/
private theorem reduced (hc : Compatible T) :
    ∃ a b, crs (T.lat a) (T.lat b) = T.N ∧ ‖T.lat a‖^2 ≤ ‖T.lat b‖^2 ∧
      |(conj (T.lat a) * T.lat b).re| ≤ ‖T.lat a‖^2/2 := by
  let P (n : ℕ) := ∃ a b, crs (T.lat a) (T.lat b) = T.N ∧
    triBeta * ‖T.lat a‖^2 = (n:ℝ)
  have ex (a b : Label) (he : crs (T.lat a) (T.lat b) = T.N) :
      ∃ n, P n ∧ triBeta * ‖T.lat a‖^2 = (n:ℝ) := by
    obtain ⟨m,hm⟩ := periods_integral hc a
    have hp : (0:ℝ) ≤ m := hm ▸ mul_nonneg triBeta_pos.le (sq_nonneg _)
    have em : triBeta * ‖T.lat a‖^2 = (m.toNat:ℝ) := by
      rw [hm]
      exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ m by exact_mod_cast hp)).symm
    exact ⟨m.toNat,⟨a,b,he,em⟩,em⟩
  have hx : ∃ n, P n := by
    obtain ⟨n,h,_⟩ := ex ![1,0] ![0,1] (by simp [lat,clat,T.area])
    exact ⟨n,h⟩
  obtain ⟨a,b,hab,hn⟩ := Nat.find_spec hx
  have ha : T.lat a ≠ 0 := by
    intro e
    apply T.N_neR
    rw [← hab,e]
    simp [crs]
  have hp := pow_pos (norm_pos_iff.mpr ha) 2
  let z := (conj (T.lat a) * T.lat b).re / ‖T.lat a‖^2
  let l := b + (-round z) • a
  have hmul : conj (T.lat a) * T.lat l =
      conj (T.lat a) * T.lat b + ((-round z : ℤ):ℂ) * ((‖T.lat a‖^2 : ℝ):ℂ) := by
    rw [show l = _ from rfl,lat_add,lat_zsmul,mul_add,
      mul_left_comm (conj (T.lat a)) _ (T.lat a),Complex.conj_mul']
    push_cast; rfl
  have hl : crs (T.lat a) (T.lat l) = T.N := by
    rw [crs,hmul,Complex.add_im,Complex.mul_im ((↑(-round z)) : ℂ),Complex.intCast_im,Complex.ofReal_im,
      mul_zero,zero_mul,add_zero,add_zero]
    exact hab
  refine ⟨a,l,hl,?_,?_⟩
  · obtain ⟨m,hm,em⟩ := ex l (-a) (by
      rw [lat_neg,crs_antisymm]; simp [crs] at hl ⊢; linarith)
    apply le_of_mul_le_mul_left _ triBeta_pos
    rw [hn,em]
    exact_mod_cast Nat.find_min' hx hm
  · rw [hmul,Complex.add_re,Complex.mul_re ((↑(-round z)) : ℂ),Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.intCast_re,Int.cast_neg,neg_mul,← sub_eq_add_neg]
    have h := mul_le_mul_of_nonneg_right (abs_sub_round z) hp.le
    have he : z * ‖T.lat a‖^2 = (conj (T.lat a) * T.lat b).re := div_mul_cancel₀ _ hp.ne'
    rw [← he,← sub_mul,abs_mul,abs_of_pos hp]
    linarith

theorem flux_bound (hc : Compatible T) (hmin : Separated T s) (hs : 0 < s) :
    (T.N:ℝ)*s^2 ≤ 1 := by
  obtain ⟨a,b,hab,hle,hd⟩ := reduced hc
  have hN : (0:ℝ) < T.N := by exact_mod_cast T.N_pos
  have ha : a ≠ 0 := by
    intro he
    apply T.N_neR
    rw [← hab,he,lat_zero]
    simp [crs]
  have he := Complex.sq_norm_sub_sq_re (conj (T.lat a) * T.lat b)
  rw [norm_mul,Complex.norm_conj,mul_pow,show (conj (T.lat a) * T.lat b).im = T.N from hab] at he
  have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hd'
  have h₁ := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖T.lat a‖)
  have hu : triBeta * ‖T.lat a‖^2 ≤ T.N := by
    apply le_of_sq_le_sq _ hN.le
    rw [mul_pow,triBeta_sq]
    nlinarith only [he,hd',h₁]
  have ht := pow_le_pow_left₀ hs.le (hmin a ha) 2
  rw [mul_pow,Real.sq_sqrt triBeta_pos.le,ak,norm_div,Complex.norm_natCast,div_pow,
    ← mul_div_assoc,le_div_iff₀ (by positivity)] at ht
  apply le_of_mul_le_mul_left _ hN
  linarith only [ht,hu]

def six (a b : Label) : Finset Label := {a,-a,b,-b,b-a,a-b}
def Frame (T : Torus) (a b : Label) : Prop :=
  rad T a = 1 ∧ T.ak b = triTau * T.ak a

theorem Frame.sides {a b : Label} (hf : Frame T a b) :
    rad T b = 1 ∧ rad T (b-a) = 1 := by
  have hr : ‖triTau - 1‖ = 1 := by rw [← triTau_sq,norm_pow,triTau_norm,one_pow]
  constructor
  · rw [rad,sk,hf.2,norm_mul,triTau_norm,one_mul]; exact hf.1
  · rw [rad,sk,ak_sub,hf.2,← sub_one_mul,norm_mul,hr,one_mul]; exact hf.1

theorem Frame.unit {a b : Label} (hf : Frame T a b) {k : Label} (hk : k ∈ six a b) :
    rad T k = 1 := by
  have ho : a-b = -(b-a) := by abel
  simp only [six,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [ho,rad_neg,hf.1,hf.sides.1,hf.sides.2]

theorem Frame.oriented {a b : Label} (hf : Frame T a b) :
    ∃ (r : ℂ) (hr : ‖r‖ = 1), T.Subperiod (triRot r hr) ∧
      T.ak a = (triRot r hr).ω 0 ∧ T.ak b = (triRot r hr).ω 1 := by
  let r := T.ak a / (triLength : ℂ)
  have hl : 0 < triLength := inv_pos.mpr (Real.sqrt_pos.mpr triBeta_pos)
  have he : ‖T.ak a‖ = triLength := by
    apply (sq_eq_sq₀ (norm_nonneg _) hl.le).mp
    rw [triLength_sq,eq_div_iff triBeta_pos.ne',mul_comm]
    exact hf.1
  have hr : ‖r‖ = 1 := by
    rw [show r = _ from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,he,div_self hl.ne']
  have h₀ : T.ak a = (triRot r hr).ω 0 := by
    rw [triRot,unitTorus_zero]
    change T.ak a = r * triBasis 0
    rw [triBasis_zero]
    exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hl.ne')).symm
  have h₁ : T.ak b = (triRot r hr).ω 1 := by
    rw [hf.2,h₀,triRot,unitTorus_zero,unitTorus_one]
    change triTau * (r * triBasis 0) = r * triBasis 1
    rw [triBasis_zero,triBasis_one]; ring
  refine ⟨r,hr,?_,h₀,h₁⟩
  have hd : det2 a b = T.N := by
    have hw := T.crs_ak a b
    rw [h₀,h₁,(triRot r hr).area,triRot_N,Nat.cast_one,eq_div_iff T.N_neR,one_mul] at hw
    exact_mod_cast hw.symm
  intro k
  refine ⟨![det2 k b,det2 a k],?_⟩
  change T.lat k = (det2 k b : ℂ) * (triRot r hr).ω 0 + (det2 a k : ℂ) * (triRot r hr).ω 1
  rw [← h₀,← h₁,ak,ak,mul_div_assoc',mul_div_assoc',← add_div,eq_div_iff T.N_ne]
  have heq : (T.N:ℂ) = det2 a b := by exact_mod_cast hd.symm
  rw [heq]
  simp only [lat,clat,det2]
  push_cast; ring

end Vortex.Rigidity
end
