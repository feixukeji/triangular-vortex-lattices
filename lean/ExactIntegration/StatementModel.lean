import Statement
import ExactEnergy.RepulsiveMinimum

/-! # Identifying the model in the statements with the Fourier calculations

Here the mixed shell condition is quantified over the entire shifted lattice.
We identify it with the condition computed using one representative per pair
of phases. All amplitudes use cell averages with the same normalization.
-/
noncomputable section
open SQ SQ.Torus
open scoped Real

namespace Vortex.Paper
variable {T : Torus} {K : ℕ}
set_option maxHeartbeats 1000000

theorem single_energy (a b : ℝ) (u : State T) : Statement.E a b u = energy a b u := rfl

theorem tuple_energy (a b α : ℝ) (X : Fin K → State T) :
    Statement.EK a b α X = multiEnergy a b α X := rfl

theorem interlaced_iff (X : Fin K → State T) : Interlaced X ↔ Statement.Interlaced X := by
  constructor
  · rintro ⟨r,hr,a,d,u,hu,hg,ht⟩
    exact ⟨r,hr,a,d,u,hu,⟨hg.pos,hg.index,hg.inside,hg.distinct⟩,ht⟩
  · rintro ⟨r,hr,a,d,u,hu,⟨hp,he,hi,hd⟩,ht⟩
    exact ⟨r,hr,a,d,u,hu,⟨hp,he,hi,hd⟩,ht⟩

theorem phase_coset (u v : State T) (x : ℂ) :
    Statement.shift u v x ↔ ∃ k : Label, x = phaseShift u v + T.ak k := by
  constructor
  · intro h
    have hh (m : Label) : mode (x-phaseShift u v) (T.lat m) = 1 := by
      apply mode_swap_eq_one
      rw [mode_sub]
      have hn : u.phase.χ m ≠ 0 := norm_ne_zero_iff.mp ((u.phase.norm m).trans_ne one_ne_zero)
      have he : mode (T.lat m) x = mode (T.lat m) (phaseShift u v) :=
        mul_left_cancel₀ hn ((h m).symm.trans (phaseShift_spec u v m))
      rw [he,mode,div_self (Complex.exp_ne_zero _)]
    obtain ⟨k,hk⟩ := (T.forall_mode_lat_iff _).mp hh
    exact ⟨k,by rw [← hk,add_sub_cancel]⟩
  · rintro ⟨k,rfl⟩ m
    change v.phase.χ m = u.phase.χ m * mode (T.lat m) _
    rw [mode_add,mode_swap_eq_one (T.mode_lat k m),mul_one]
    exact phaseShift_spec u v m

theorem spectral_iff (α : ℝ) (X : Fin K → State T) :
    RepulsiveConditions α X ↔ Statement.spectral α X := by
  have hnorm (i j : Fin K) (k : Label) :
      ‖mixedFreq (X i) (X j) k‖ = ‖phaseShift (X i) (X j) + T.ak k‖ := by
    simp [mixedFreq]
  have hne (i j : Fin K) (k : Label) :
      mixedFreq (X i) (X j) k ≠ 0 ↔ phaseShift (X i) (X j) + T.ak k ≠ 0 := by
    rw [← norm_ne_zero_iff,hnorm,norm_ne_zero_iff]
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht,fun hp => ⟨(h hp).1,(h hp).2.1,?_⟩⟩
    intro i j x hx
    obtain ⟨k,rfl⟩ := (phase_coset (X i) (X j) x).mp hx
    intro hn hm
    obtain ⟨n,hn',he⟩ := (h hp).2.2 i j k ((hne i j k).mpr hn) hm
    rw [hnorm] at he
    exact ⟨n,hn',he⟩
  · rintro ⟨ht,h⟩
    refine ⟨ht,fun hp => ⟨(h hp).1,(h hp).2.1,?_⟩⟩
    intro i j k hn hm
    rw [hnorm]
    exact (h hp).2.2 i j _ ((phase_coset (X i) (X j) _).mpr ⟨k,rfl⟩) ((hne i j k).mp hn) hm

end Vortex.Paper
end
