import Sparse3D

#print Sparse3D.LocalInverse
#print Sparse3D.GlobalCover
#print Sparse3D.HarmonicAt
#print Sparse3D.Sparse
#print Sparse3D.Algebraic.Proper
#check Sparse3D.slab_lift
#print axioms Sparse3D.slab_lift
#check Sparse3D.Zeros.vanishes
#print axioms Sparse3D.Zeros.vanishes
#check Sparse3D.Zeros.zero_count
#print axioms Sparse3D.Zeros.zero_count
#check Sparse3D.Lines.column_zeros
#print axioms Sparse3D.Lines.column_zeros
#check Sparse3D.Lines.row_zeros
#print axioms Sparse3D.Lines.row_zeros
#check Sparse3D.rectangle_missing
#print axioms Sparse3D.rectangle_missing
#check Sparse3D.stack_missing
#print axioms Sparse3D.stack_missing
#check Sparse3D.narrow_density
#print axioms Sparse3D.narrow_density
#check Sparse3D.narrow_offsets
#print axioms Sparse3D.narrow_offsets
#check Sparse3D.Form.raise_order
#print axioms Sparse3D.Form.raise_order
#check Sparse3D.plane_tangent
#print axioms Sparse3D.plane_tangent
#check Sparse3D.mixed_B
#print axioms Sparse3D.mixed_B
#check Sparse3D.isolate_recursions
#print axioms Sparse3D.isolate_recursions
#check Sparse3D.isolated_missing
#print axioms Sparse3D.isolated_missing
#check Sparse3D.isolated_count
#print axioms Sparse3D.isolated_count
#check Sparse3D.section_card
#print axioms Sparse3D.section_card
#check Sparse3D.private_lower
#print axioms Sparse3D.private_lower
#check Sparse3D.family_lower
#print axioms Sparse3D.family_lower
#check Sparse3D.family_upper
#print axioms Sparse3D.family_upper
#check Sparse3D.normalized_single_plane_lower
#print axioms Sparse3D.normalized_single_plane_lower
#check Sparse3D.model_card
#print axioms Sparse3D.model_card
#check Sparse3D.m3_upper
#print axioms Sparse3D.m3_upper
#check Sparse3D.m3_attained
#print axioms Sparse3D.m3_attained
#check Sparse3D.integral_density
#print axioms Sparse3D.integral_density
#check Sparse3D.tendsto_density
#print axioms Sparse3D.tendsto_density
#check Sparse3D.Algebraic.polynomial_bound
#print axioms Sparse3D.Algebraic.polynomial_bound
#check Sparse3D.Algebraic.closure_eq
#print axioms Sparse3D.Algebraic.closure_eq
#check Sparse3D.Algebraic.unique_cover
#print axioms Sparse3D.Algebraic.unique_cover
#check Sparse3D.UniformCover.global
#print axioms Sparse3D.UniformCover.global
#check Sparse3D.proper_sparse
#print axioms Sparse3D.proper_sparse
#check Sparse3D.finite_cover_classification
#print axioms Sparse3D.finite_cover_classification
#check Sparse3D.stable_subfamily
#print axioms Sparse3D.stable_subfamily
#check Sparse3D.centered_lower
#print axioms Sparse3D.centered_lower
#check Sparse3D.Sharp.count_estimate
#print axioms Sparse3D.Sharp.count_estimate
#check Sparse3D.global_equivalence
#print axioms Sparse3D.global_equivalence
#check Sparse3D.m3_limit
#print axioms Sparse3D.m3_limit
#check Sparse3D.sharp_count
#print axioms Sparse3D.sharp_count
#check Sparse3D.optimal_slab_lift
#print axioms Sparse3D.optimal_slab_lift
#check Sparse3D.vertical_sharp
#print axioms Sparse3D.vertical_sharp
#print Sparse3D.ShiftCount.CancellationInput
#print Sparse3D.ShiftCount.Cancels
#print Sparse3D.ShiftCount.chain
#print Sparse3D.ShiftCount.factor
#print Sparse3D.ShiftCount.displacement
#print Sparse3D.ShiftCount.Forces
#check Sparse3D.ShiftCount.transverse
#print axioms Sparse3D.ShiftCount.transverse
#check Sparse3D.ShiftCount.mixed_decode
#print axioms Sparse3D.ShiftCount.mixed_decode
#check Sparse3D.ShiftCount.single_decode
#print axioms Sparse3D.ShiftCount.single_decode
#check Sparse3D.ShiftCount.seed_bound
#print axioms Sparse3D.ShiftCount.seed_bound
#check Sparse3D.ShiftCount.single_bound
#print axioms Sparse3D.ShiftCount.single_bound
#check Sparse3D.ShiftCount.mixed_bound
#print axioms Sparse3D.ShiftCount.mixed_bound
#check Sparse3D.ShiftCount.cubic_or_plane
#print axioms Sparse3D.ShiftCount.cubic_or_plane
#check Sparse3D.ShiftCount.extract
#print axioms Sparse3D.ShiftCount.extract
#check Sparse3D.ShiftCount.chain_support
#print axioms Sparse3D.ShiftCount.chain_support
#check Sparse3D.ShiftCount.forces_from_chain
#print axioms Sparse3D.ShiftCount.forces_from_chain
#check Sparse3D.ShiftCount.cover_from_cancellation
#print axioms Sparse3D.ShiftCount.cover_from_cancellation
#check Sparse3D.ShiftCount.local_of_cancellation
#print axioms Sparse3D.ShiftCount.local_of_cancellation
#check Sparse3D.ShiftCount.consequences
#print axioms Sparse3D.ShiftCount.consequences

/- Inspect every logical declaration, including private and generated lemmas. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← Lean.getEnv
  let mut visited : Lean.NameSet := {}
  let mut total : Lean.NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Sparse3D).isPrefixOf mod do continue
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
