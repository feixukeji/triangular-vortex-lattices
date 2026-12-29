import ExactIntegration.ContactTransfer

/-!
# The projective form of the rigidity bound

For an arbitrary nonzero field, the contact energy of its unit
representative is the Abrikosov ratio. The distance minimizes over unit
representatives with all constant phases. The exponent of the period
quotient gives the other two lower bounds in Yu's equation (2).
-/

noncomputable section
open SQ SQ.Torus
open TriangularVortexLattices.ExactCertificates.Interpolation
open scoped Real Classical ComplexConjugate
namespace Vortex
set_option maxHeartbeats 800000
variable {T S : Torus} {p : T.Phase}

def representative (x : Sp p) (hx : x ≠ 0) : State T :=
  State.mk p ((‖x‖ : ℂ)⁻¹ • x) (by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg x),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])

def abrikosovRatio (x : Sp p) :=
  cellAvg T.ω (fun z => ‖x.fn z‖^4) / (cellAvg T.ω (fun z => ‖x.fn z‖^2))^2

theorem abrikosovRatio_eq (x : Sp p) (hx : x ≠ 0) :
    abrikosovRatio x = cellAvg T.ω (fun z => density (representative x hx) z ^ 2) := by
  have e (z : ℂ) :
      density (representative x hx) z ^ 2 = ‖x‖⁻¹ ^ 4 * ‖x.fn z‖^4 := by
    change (‖(‖x‖ : ℂ)⁻¹ * x.fn z‖ ^ 2) ^ 2 = _
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    ring
  change cellAvg T.ω _ / (ms x)^2 = _
  simp_rw [e,← norm_sq_eq_mass x,cellAvg,intervalIntegral.integral_const_mul]
  rw [div_eq_inv_mul,inv_pow,← pow_mul]

theorem triangularFamily_smul {v : Sp p} (hv : v ∈ triangularFamily p)
    {c : ℂ} (hc : ‖c‖ = 1) : c • v ∈ triangularFamily p := by
  obtain ⟨hn,ht⟩ := hv
  refine ⟨by simp [norm_smul, hc, hn], (triangular_iff_quasiPeriodic _).mpr ?_⟩
  obtain ⟨r,hr,h,hq⟩ := (triangular_iff_quasiPeriodic _).mp ht
  refine ⟨r,hr,h,fun k => ?_⟩
  obtain ⟨d,hd,he⟩ := hq k
  refine ⟨d,hd,fun z => ?_⟩
  change magTrans _ (c • v.fn) z = d * (c * v.fn z)
  change ∀ z, magTrans _ v.fn z = d * v.fn z at he
  rw [magTrans_smul,Pi.smul_apply,smul_eq_mul,he,mul_left_comm]

/-- An integer annihilating the quotient of the two period lattices. -/
def periodMultiple (T S : Torus) (n : ℕ) : Prop :=
  0 < n ∧ ∀ j, ∃ k, (n:ℂ) * S.lat j = T.lat k

theorem flux_multiple (h : T.Subperiod S) (hs : S.N = 1) :
    periodMultiple T S T.N := by
  refine ⟨T.N_pos,fun j => ?_⟩
  obtain ⟨k,hk⟩ := h.ak j
  rw [ak,hs,Nat.cast_one,div_one,ak] at hk
  exact ⟨k,by rw [hk, mul_div_cancel₀ _ T.N_ne]⟩

def periodExponent (h : T.Subperiod S) (hs : S.N = 1) : ℕ :=
  Nat.find (show ∃ n, periodMultiple T S n from ⟨_,flux_multiple h hs⟩)

theorem periodExponent_least (h : T.Subperiod S) (hs : S.N = 1) :
    IsLeast {n | periodMultiple T S n} (periodExponent h hs) :=
  ⟨Nat.find_spec _,fun _ hn => Nat.find_min' _ hn⟩

theorem exponent_lengths {r : ℂ} {hr : ‖r‖ = 1} (h : T.Subperiod (triRot r hr)) :
    let n := periodExponent h (triRot_N r hr)
    (T.N:ℝ)⁻¹ ≤ (n:ℝ)⁻¹ ∧ (n:ℝ)⁻¹ ≤ √beta * reciprocalMinimum T := by
  let n := periodExponent h (triRot_N r hr)
  have hn := periodExponent_least h (triRot_N r hr)
  have hm : periodMultiple T (triRot r hr) n := hn.1
  have hp : 0 < (n:ℝ) := by exact_mod_cast hm.1
  refine ⟨?_,?_⟩
  · have hle : (n:ℝ) ≤ T.N := by exact_mod_cast hn.2 (flux_multiple h (triRot_N r hr))
    simpa only [one_div] using one_div_le_one_div_of_le hp hle
  obtain ⟨k,_,he⟩ := reciprocalMinimum_attained T
  have hmode (j : Label) : mode ((n:ℂ)*T.ak k) ((triRot r hr).lat j) = 1 := by
    obtain ⟨l,hl⟩ := hm.2 j
    have eq : mode ((n:ℂ)*T.ak k) ((triRot r hr).lat j) =
        mode (T.ak k) ((n:ℂ)*(triRot r hr).lat j) := by
      simp only [mode,crs,map_mul,map_natCast,mul_assoc,mul_left_comm]
    rw [eq,hl,mode_lat]
  obtain ⟨j,hj⟩ := ((triRot r hr).forall_mode_lat_iff _).mp hmode
  rw [show (triRot r hr).ak j = (triRot r hr).lat j by
    rw [ak,triRot_N,Nat.cast_one,div_one]] at hj
  have eq : ((n:ℝ)*(√beta * reciprocalMinimum T))^2 = (eisNorm j:ℝ) := by
    rw [← triRot_shell r hr,← hj,norm_mul,Complex.norm_natCast,he,freq_norm,
      mul_left_comm,mul_pow,Real.sq_sqrt beta_pos.le]
    rfl
  have hv := mul_pos hp (mul_pos (Real.sqrt_pos.mpr beta_pos) (reciprocalMinimum_pos T))
  have hz : 0 < eisNorm j := by exact_mod_cast (sq_pos_of_pos hv).trans_eq eq
  rw [inv_le_iff_one_le_mul₀ hp, mul_comm _ (n:ℝ)]
  apply le_of_sq_le_sq _ hv.le
  rw [eq,one_pow]
  exact_mod_cast (by omega : 1 ≤ eisNorm j)

namespace Repulsive.SingleChecks
variable {I : FiniteInverse (-1)} (h : SingleChecks I)

include h in
theorem contact_equality (u : State T) :
    cellAvg T.ω (fun z => density u z^2) = theta triTorus (G 1) ↔ Triangular u := by
  have e : w 0 0 = G 1 := by funext x; simp [w]
  have he := (h.ground_state le_rfl (b₁_pos le_rfl).le u).2
  rw [energy_eq, e, contact_parseval] at he
  simpa only [sq] using he

include h in
theorem projective_minimum (hc : Compatible T) (u : State T) :
    IsLeast {d : ℝ | ∃ v ∈ triangularFamily u.phase, ∃ c : ℂ, ‖c‖ = 1 ∧
      d = ‖u.u - c • v‖} (triangularDist u) := by
  obtain ⟨v,hv,he⟩ := (h.triangularFamily_compact u.phase).exists_infDist_eq_dist
    (triangularFamily_nonempty _ hc) u.u
  refine ⟨⟨v,hv,1,norm_one,by rw [one_smul,triangularDist,he,dist_eq_norm]⟩,?_⟩
  rintro _ ⟨y,hy,c,hc',rfl⟩
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (triangularFamily_smul hy hc')

include h in
theorem ray_bound {r : ℂ} {hr : ‖r‖ = 1} (hc : T.Subperiod (triRot r hr))
    (x : Sp p) (hx : x ≠ 0) :
    let u := representative x hx
    let d := triangularDist u
    let n := periodExponent hc (triRot_N r hr)
    IsLeast {a : ℝ | ∃ v ∈ triangularFamily u.phase, ∃ c : ℂ, ‖c‖ = 1 ∧
      a = ‖u.u - c • v‖} d ∧
    (1/10^201 * (T.N:ℝ)⁻¹^4 * d^2 ≤ 1/10^201 * (n:ℝ)⁻¹^4 * d^2) ∧
    (1/10^201 * (n:ℝ)⁻¹^4 * d^2 ≤ 1/10^201 * (√beta * reciprocalMinimum T)^4 * d^2) ∧
    (1/10^201 * (√beta * reciprocalMinimum T)^4 * d^2 ≤ abrikosovRatio x - theta triTorus (G 1)) ∧
    (abrikosovRatio x = theta triTorus (G 1) ↔ Triangular u) := by
  have ht : Compatible T := ⟨r,hr,hc⟩
  obtain ⟨hl,hu⟩ := exponent_lengths hc
  dsimp only
  rw [abrikosovRatio_eq x hx]
  refine ⟨h.projective_minimum ht _,?_,?_,h.quantitative_contact ht _,h.contact_equality _⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hl 4) (by positivity)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu 4) (by positivity)) (sq_nonneg _)

end Repulsive.SingleChecks
end Vortex
end
