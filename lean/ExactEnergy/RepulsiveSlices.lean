import ExactEnergy.RepulsiveRowTests
section
open SQ Set TriangularVortexLattices
open TriangularVortexLattices.ExactCertificates
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical
namespace Vortex.Repulsive
namespace Rows
open Elimination SQC Bounds
variable {z σ d a t : ℝ}

open Compact
namespace Packing
set_option maxRecDepth 14000
set_option maxHeartbeats 18000000

def slice (f : ℕ → Bool) (start length : ℕ) :=
  allUpto (fun i => f (start+i)) length

lemma appendSlice {f : ℕ → Bool} {start length : ℕ}
    (h : allUpto f start) (h' : slice f start length) : allUpto f (start+length) := by
  induction length with
  | zero => exact h
  | succ n ih =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h'
    exact Bool.and_eq_true_iff.mpr ⟨hx,ih hy⟩

lemma firstSlice {f : ℕ → Bool} {n : ℕ} (h : slice f 0 n) : allUpto f n := by
  simpa only [slice,zero_add] using h

end Packing

end Rows
end Vortex.Repulsive
end
