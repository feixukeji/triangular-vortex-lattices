import Main
import Lean

/-!
# Dependency audit of the local mathematical development

Iterate over every constant of each imported project module, including
private declarations, definitions and generated code. Print the module,
name and transitive axiom dependencies of each declaration. `build.py`
also checks the list of modules against the local source tree.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let roots := [`SQ, `Vortex, `ExactEnergy, `ExactCertificates, `ExactFourier,
    `ExactIntegration, `TriangularVortexLattices, `Statement, `Main]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut numModules : Nat := 0
  let mut numTheorems : Nat := 0
  let mut numDeclarations : Nat := 0
  let mut used := NameSet.empty
  for modName in env.header.moduleNames do
    unless roots.contains modName.getRoot do continue
    let some idx := env.getModuleIdx? modName | throwError "Missing module {modName}"
    numModules := numModules + 1
    IO.println s!"MODULE {modName}"
    for decl in env.header.moduleData[idx.toNat]!.constants do
      numDeclarations := numDeclarations + 1
      match decl with
      | .axiomInfo a => throwError "Axiom {a.name} declared by {modName}"
      | .thmInfo _ => numTheorems := numTheorems + 1
      | _ => pure ()
      let axs ← collectAxioms decl.name
      IO.println s!"  {decl.name} {axs.toList}"
      for ax in axs do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} used by {decl.name} in {modName}"
        used := used.insert ax
  if numTheorems == 0 then throwError "No local theorem declarations were found"
  logInfo m!"Audited {numDeclarations} declarations ({numTheorems} theorems) in {numModules} local modules"
  logInfo m!"Transitive axioms {used.toList}"

#print axioms Vortex.collapse_theorem
#print axioms Vortex.trialSequence_rate
#print axioms Vortex.square_relative_error
#print axioms Vortex.criticalThickness_enclosure
#print axioms Vortex.criticalThickness₂_enclosure
#print axioms Vortex.attractive_endpoint
#print axioms Vortex.repulsive_contact_counterexample
#print axioms Vortex.nodeGap_zero_iff
#print axioms Vortex.interlaced_iff_gaps
#print axioms Vortex.mixture_of_moments
#print axioms Vortex.Paper.collapse
#print axioms Vortex.Paper.thickness_crossings
#print axioms Vortex.gaussian_spectrum_strict
#print axioms Vortex.Repulsive.Rows.close_minus
#print axioms Vortex.Repulsive.Rows.close_plus
#print axioms Vortex.node_gap_correlation_limits
#print axioms Vortex.density_fourier
#print axioms Vortex.schwartz_pairing
#print axioms Vortex.B_nonneg
#print axioms Vortex.B_odd
#print axioms Vortex.B_triangular
#print axioms Vortex.single_threshold_table
#print axioms Vortex.repulsive_window_table
#print axioms Vortex.distance_from_nodes
#print axioms Vortex.Repulsive.verified
#print axioms Vortex.Paper.lemmaA
#print axioms Vortex.Paper.lemmaB
#print axioms Vortex.Paper.admissibility
#print axioms Vortex.Paper.ground
#print axioms Vortex.Paper.minimum
#print axioms Vortex.Paper.main
#print axioms Vortex.Paper.physical
#print axioms Vortex.Paper.projected_ground
#print axioms Vortex.Paper.node_limit
#print axioms Vortex.Paper.stability
#print axioms Vortex.Paper.rep
#print axioms Vortex.Paper.multierror
#print axioms Vortex.Paper.att
#print axioms Vortex.Paper.contact
#print axioms Vortex.Paper.contact_rigidity
#print axioms Vortex.Paper.projective_rigidity
#print axioms Vortex.Paper.quantitative_distance
#print axioms Vortex.Paper.compact_tests
