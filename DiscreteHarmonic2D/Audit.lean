import PlanarHarmonic

#check PlanarHarmonic.Harmonic.constant_of_bounded
#print axioms PlanarHarmonic.Harmonic.constant_of_bounded
#check PlanarHarmonic.energy_bound
#print axioms PlanarHarmonic.energy_bound
#check PlanarHarmonic.opposite
#print axioms PlanarHarmonic.opposite
#check PlanarHarmonic.low_slope_density
#print axioms PlanarHarmonic.low_slope_density
#check PlanarHarmonic.polynomial_density
#print axioms PlanarHarmonic.polynomial_density
#check PlanarHarmonic.polynomial_one_sided
#print axioms PlanarHarmonic.polynomial_one_sided
#check PlanarHarmonic.alternating_rolle
#print axioms PlanarHarmonic.alternating_rolle
#check PlanarHarmonic.alternating_endpoint
#print axioms PlanarHarmonic.alternating_endpoint
#check PlanarHarmonic.common_shell
#print axioms PlanarHarmonic.common_shell
#check PlanarHarmonic.alternating_nodes
#print axioms PlanarHarmonic.alternating_nodes
#check PlanarHarmonic.shell_of_diagonal
#print axioms PlanarHarmonic.shell_of_diagonal
#check PlanarHarmonic.planar_of_local
#print axioms PlanarHarmonic.planar_of_local
#check PlanarHarmonic.row_step
#print axioms PlanarHarmonic.row_step
#check PlanarHarmonic.propagated_diff
#print axioms PlanarHarmonic.propagated_diff
#check PlanarHarmonic.right_half
#print axioms PlanarHarmonic.right_half
#check PlanarHarmonic.layer_bound
#print axioms PlanarHarmonic.layer_bound
#check PlanarHarmonic.single_shell
#print axioms PlanarHarmonic.single_shell
#check PlanarHarmonic.shell_closed
#print axioms PlanarHarmonic.shell_closed
#check PlanarHarmonic.sparse_threshold_type
#print axioms PlanarHarmonic.sparse_threshold_type
#check PlanarHarmonic.planar_of_detection
#print axioms PlanarHarmonic.planar_of_detection
#check PlanarHarmonic.Characters.ZeroAt.critical
#print axioms PlanarHarmonic.Characters.ZeroAt.critical
#check PlanarHarmonic.Characters.real_torus_jacobian
#print axioms PlanarHarmonic.Characters.real_torus_jacobian
#check PlanarHarmonic.select_contact
#print axioms PlanarHarmonic.select_contact
#check PlanarHarmonic.close_centers
#print axioms PlanarHarmonic.close_centers
#check PlanarHarmonic.area_transfer
#print axioms PlanarHarmonic.area_transfer
#check PlanarHarmonic.detection_of_contacts
#print axioms PlanarHarmonic.detection_of_contacts
#check PlanarHarmonic.planar_of_contacts
#print axioms PlanarHarmonic.planar_of_contacts
#check PlanarHarmonic.profile_bounds
#print axioms PlanarHarmonic.profile_bounds
#check PlanarHarmonic.profile_equation
#print axioms PlanarHarmonic.profile_equation
#check PlanarHarmonic.spreads_of_profile
#print axioms PlanarHarmonic.spreads_of_profile
#check PlanarHarmonic.contacts_of_oscillation
#print axioms PlanarHarmonic.contacts_of_oscillation
#check PlanarHarmonic.planar_of_oscillation
#print axioms PlanarHarmonic.planar_of_oscillation

/- Inspect every logical declaration, including private and generated lemmas. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← Lean.getEnv
  let mut visited : Lean.NameSet := {}
  let mut total : Lean.NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`PlanarHarmonic).isPrefixOf mod do continue
    for key in data.constNames do
      let some decl := env.find? key | throwError "Missing {key}"
      if (decl.isUnsafe || decl.isPartial) && key.toString.endsWith "._unsafe_rec" then
        continue
      if decl.isUnsafe || decl.isPartial || decl.isAxiom then
        throwError "Unexpected declaration {key}"
      if visited.contains key then continue
      visited := visited.insert key
      for ax in (← Lean.collectAxioms key) do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {key}"
        total := total.insert ax
  let n := visited.toArray.size
  if n == 0 then throwError "No project declarations"
  Lean.logInfo m!"Checked axiom dependencies of all {n} logical declarations. Union = {total.toArray}"
