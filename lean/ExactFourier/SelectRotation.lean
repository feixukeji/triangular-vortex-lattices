import ExactFourier.LimitCorrelation
import Mathlib.MeasureTheory.Group.Circle

/-!
# Measurable choice of the orientation of a triangular density

For a prescribed triangular state we choose the least possible angle in
[-π,π]. The shift is reduced to a closed cell and the multiplier A is
encoded as 1/(1+A). The projection of the closed graph is therefore
closed. The choice uses only the translation class of the input.
-/

open SQ SQ.Torus MeasureTheory Set Filter
open scoped Real Topology

namespace Vortex
noncomputable section
set_option maxHeartbeats 650000

def shiftPlane (x : ℂ) (d : C(ℂ,ℝ)) : C(ℂ,ℝ) :=
  ⟨fun z => d (x+z), by fun_prop⟩

theorem continuous_shiftPlane : Continuous (Function.uncurry shiftPlane) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℂ × C(ℂ,ℝ)) × ℂ => p.1.2 (p.1.1+p.2))
  fun_prop

namespace Orientation
variable (t : State triTorus)

private abbrev UnitSeg := Icc (0:ℝ) 1
private abbrev Box := UnitSeg × UnitSeg
private def cell (p : Box) := originPoint triTorus (p.1.val,p.2.val)

private theorem reduce (c : ℂ) :
    ∃ p : Box, ∀ x, density t (x + cell p) = density t (x + c) := by
  obtain ⟨a,b,rfl⟩ := triTorus.coords c
  let p : Box := (⟨Int.fract a, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract b, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  refine ⟨p, fun x => ?_⟩
  have he : x + cell p = x + ((a:ℂ)*triTorus.ω 0 + (b:ℂ)*triTorus.ω 1)
      - triTorus.lat ![⌊a⌋,⌊b⌋] := by
    simp [cell,p,originPoint,lat,clat,Int.fract,-Int.self_sub_floor]
    ring
  rw [he]
  exact Complex.ofReal_injective (density_periodic t _ _)

private lemma not_identically_zero : ∃ z, density t z ≠ 0 := by
  by_contra! hn
  have h := origin_density_mean t 0
  simp_rw [originField_density, hn, integral_zero] at h
  exact zero_ne_one h

def Represents (d : C(ℂ,ℝ)) (r : Circle) :=
  ∃ (A : ℝ) (c : ℂ), 0 ≤ A ∧ ∀ z, d z = A * density t (r.val * z + c)

theorem represents_shift (x : ℂ) (d : C(ℂ,ℝ)) (r : Circle) :
    Represents t (shiftPlane x d) r ↔ Represents t d r := by
  constructor
  · rintro ⟨A,c,hA,h⟩
    refine ⟨A,c-r.val*x,hA,fun z => ?_⟩
    have he : d (x+(z-x)) = _ := h (z-x)
    rw [add_sub_cancel,mul_sub,sub_add_eq_add_sub,add_sub_assoc] at he
    exact he
  · rintro ⟨A,c,hA,h⟩
    refine ⟨A,r.val*x+c,hA,fun z => ?_⟩
    change d (x+z) = _
    rw [h, mul_add, add_comm (r.val*x), add_assoc]

private theorem projective_iff (d : C(ℂ,ℝ)) (r : Circle) :
    Represents t d r ↔ ∃ q : UnitSeg × Box,
      ∀ z, q.1.val * d z = (1-q.1.val) * density t (r.val*z + cell q.2) := by
  constructor
  · rintro ⟨A,c,hA,h⟩
    obtain ⟨p,hp⟩ := reduce t c
    have h₀ : 0 < 1 + A := by positivity
    refine ⟨(⟨1/(1+A),by positivity,(div_le_one h₀).mpr (by linarith)⟩,p),fun z => ?_⟩
    dsimp only
    rw [hp,h]
    field_simp
    ring
  · rintro ⟨⟨u,p⟩,h⟩
    dsimp only at h
    have hu : u.val ≠ 0 := by
      intro he
      obtain ⟨z,hz⟩ := not_identically_zero t
      have hr : r.val ≠ 0 := Circle.coe_ne_zero r
      have hh := h ((z-cell p)/r.val)
      rw [he,zero_mul,sub_zero,one_mul,mul_div_cancel₀ _ hr,sub_add_cancel] at hh
      exact hz hh.symm
    refine ⟨(1-u.val)/u.val,cell p,div_nonneg (sub_nonneg.mpr u.property.2) u.property.1,
      fun z => ?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hu,mul_comm]
    exact h z

private abbrev Angle := Icc (-π) π

def angles (d : C(ℂ,ℝ)) : Set ℝ :=
  {a | a ∈ Icc (-π) π ∧ Represents t d (Circle.exp a)}

theorem closed_rep :
    IsClosed {p : C(ℂ,ℝ) × ℝ | Represents t p.1 (Circle.exp p.2)} := by
  let S := {p : (C(ℂ,ℝ) × ℝ) × (UnitSeg × Box) | ∀ z : ℂ,
    p.2.1.val * p.1.1 z = (1-p.2.1.val) *
      density t ((Circle.exp p.1.2).val*z + cell p.2.2)}
  have hs : IsClosed S := by
    unfold S
    rw [ofPred_forall]
    apply isClosed_iInter
    intro z
    apply isClosed_eq
    · fun_prop
    · have hc := density_continuous t
      unfold cell originPoint
      fun_prop
  have he : {p : C(ℂ,ℝ) × ℝ | Represents t p.1 (Circle.exp p.2)} = Prod.fst '' S := by
    ext p
    rw [mem_ofPred, projective_iff]
    exact ⟨fun ⟨q,h⟩ => ⟨(p,q),h,rfl⟩, by rintro ⟨⟨a,q⟩,h,rfl⟩; exact ⟨q,h⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

theorem compact_angles (d : C(ℂ,ℝ)) : IsCompact (angles t d) :=
  isCompact_Icc.inter_right ((closed_rep t).preimage
    (show Continuous (fun a : ℝ => (d,a)) by fun_prop))

private theorem closed_below (b : ℝ) :
    IsClosed {d : C(ℂ,ℝ) | ∃ a ∈ angles t d, a ≤ b} := by
  let S := {p : C(ℂ,ℝ) × Angle | Represents t p.1 (Circle.exp p.2.val) ∧ p.2.val ≤ b}
  have hs : IsClosed S := ((closed_rep t).preimage
    (show Continuous (fun p : C(ℂ,ℝ) × Angle => (p.1,p.2.val)) by fun_prop)).inter
    (isClosed_le (show Continuous (fun p : C(ℂ,ℝ) × Angle => p.2.val) by fun_prop)
      (continuous_const (y := b)))
  have he : {d : C(ℂ,ℝ) | ∃ a ∈ angles t d, a ≤ b} = Prod.fst '' S := by
    ext d
    constructor
    · rintro ⟨a,⟨ha,h⟩,hb⟩
      exact ⟨(d,⟨a,ha⟩),⟨h,hb⟩,rfl⟩
    · rintro ⟨⟨d,a⟩,⟨h,hb⟩,rfl⟩
      exact ⟨_,⟨a.property,h⟩,hb⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

def angle (d : C(ℂ,ℝ)) := sInf (angles t d)
def rotation (d : C(ℂ,ℝ)) := Circle.exp (angle t d)

theorem measurable_angle : Measurable (angle t) := by
  apply measurable_of_Iic
  intro b
  have he : angle t ⁻¹' Iic b =
      {d | ∃ a ∈ angles t d, a ≤ b} ∪
      ({d | ∃ a ∈ angles t d, a ≤ π}ᶜ ∩ {_d : C(ℂ,ℝ) | (0:ℝ) ≤ b}) := by
    ext d
    simp only [mem_preimage,mem_Iic,mem_union,mem_compl_iff,mem_inter_iff,mem_ofPred,angle]
    by_cases h : (angles t d).Nonempty
    · have hh := (compact_angles t d).sInf_mem h
      have hg : ∃ a ∈ angles t d, a ≤ π := ⟨_,hh,hh.1.2⟩
      simp only [hg,not_true_eq_false,false_and,or_false]
      exact ⟨fun hb => ⟨_,hh,hb⟩,fun ⟨_,ha,hb⟩ =>
        (csInf_le (compact_angles t d).bddBelow ha).trans hb⟩
    · simp [not_nonempty_iff_eq_empty.mp h]
  rw [he]
  exact (closed_below t b).measurableSet.union
    ((closed_below t π).measurableSet.compl.inter (MeasurableSet.const _))

theorem measurable_rotation : Measurable (rotation t) :=
  Circle.exp.continuous.measurable.comp (measurable_angle t)

theorem rotation_shift (x : ℂ) (d : C(ℂ,ℝ)) :
    rotation t (shiftPlane x d) = rotation t d := by
  have h : angles t (shiftPlane x d) = angles t d := by
    ext a
    simp only [angles,mem_ofPred,represents_shift]
  rw [rotation,angle,h]
  rfl

theorem selected (d : C(ℂ,ℝ))
    (h : ∃ (r c : ℂ) (A : ℝ), ‖r‖ = 1 ∧ 0 ≤ A ∧ ∀ z, d z = A * density t (r*(z-c))) :
    Represents t d (rotation t d) := by
  obtain ⟨r,c,A,hr,hA,he⟩ := h
  have harg : (Circle.exp r.arg).val = r := by
    rw [Circle.coe_exp]
    simpa [hr] using Complex.norm_mul_exp_arg_mul_I r
  have hn : (angles t d).Nonempty := by
    refine ⟨r.arg,⟨(Complex.neg_pi_lt_arg r).le,Complex.arg_le_pi _⟩,A,-(r*c),hA,fun z => ?_⟩
    rw [he,harg,mul_sub,sub_eq_add_neg]
  exact ((compact_angles t d).sInf_mem hn).2

end Orientation
end
end Vortex
