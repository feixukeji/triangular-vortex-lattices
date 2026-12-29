import ExactEnergy.RepulsiveTests

/-!
# The ten finite test families

Two scalar, six bilateral and two endpoint computations suffice for
the continuum of profile parameters and all Eisenstein norms K > 1.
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

variable {Im : FiniteInverse (-1)} {Ip : FiniteInverse 1}

set_option maxRecDepth 4800

theorem single (hm : ScalarRows Im .minus) (hp : ScalarRows Im .plus) :
    SingleChecks Im := by
  constructor
  · intro s hs hs'
    obtain ⟨z,hz,rfl⟩ := surjective_s hs hs'
    have he := hm.test hz
    rw [(source_scalar hz).1,scalar_free _ (Or.inl rfl) _ _ hz] at he
    exact ⟨_,_,_,he⟩
  · intro s hs hs'
    obtain ⟨z,hz,rfl⟩ := surjective_s hs hs'
    have he := hp.test hz
    rw [(source_scalar hz).2,scalar_free _ (Or.inr rfl) _ _ hz] at he
    obtain ⟨hl,hr⟩ := laguerreAt_check .plus hz.le
    exact ⟨_,hl,hr.le,_,_,_,he⟩

structure SmallRows (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1) (d : ℝ) : Prop where
  upper : BilateralRows Im Ip .upper d (upperAmplitude d)
  lower : BilateralRows Im Ip .lower d (lowerAmplitude d)

theorem SmallRows.checks (h : SmallRows Im Ip d) : SmallChecks Im Ip d := by
  constructor
  · intro s hs hs'
    obtain ⟨z,hz,rfl⟩ := surjective_s hs hs'
    have he := h.upper.test hz
    rw [source_upper _ _ hz,upper_free _ _ hz,upper_free _ _ hz] at he
    exact he
  · intro s hs hs'
    obtain ⟨z,hz,rfl⟩ := surjective_s hs hs'
    have he := h.lower.test hz
    rw [source_lower _ _ hz,lower_free _ _ hz,lower_free _ _ hz] at he
    exact he

structure FiniteTests (Im : FiniteInverse (-1)) (Ip : FiniteInverse 1) : Prop where
  minus : ScalarRows Im .minus
  plus : ScalarRows Im .plus
  three : SmallRows Im Ip 3
  four : SmallRows Im Ip 4
  seven : SmallRows Im Ip 7
  left : BilateralChecks Im Ip (envelope 0) 1
  right : BilateralChecks Im Ip (envelope (1/30)) 1

theorem FiniteTests.single (h : FiniteTests Im Ip) : SingleChecks Im := Rows.single h.minus h.plus

theorem FiniteTests.multi (h : FiniteTests Im Ip) : MultiChecks Im Ip :=
  ⟨h.three.checks,h.four.checks,h.seven.checks,h.left,h.right⟩

end Rows
end Vortex.Repulsive
end
