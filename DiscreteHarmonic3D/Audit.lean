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

/- Added checks -/
#print Sparse3D.ShiftCount.D
#print Sparse3D.ShiftCount.UniformOrder
#print Sparse3D.External.Extension
#print Sparse3D.External.Wang
#print Sparse3D.Slices.Coarea
#print Sparse3D.Slices.Parametrization
#print Sparse3D.Slices.Pure
#print Sparse3D.Slices.Weak
#print Sparse3D.Slices.TangentField
#print Sparse3D.Slices.Ports
#print Sparse3D.Slices.Escape
#print Sparse3D.Slices.ApproxTangent
#print Sparse3D.Slices.StrongTangent
#print Sparse3D.FiniteArea.Approx
#print Sparse3D.FiniteArea.InnerLimit
#check Sparse3D.ShiftCount.interpolation
#print axioms Sparse3D.ShiftCount.interpolation
#check Sparse3D.ShiftCount.stencil
#print axioms Sparse3D.ShiftCount.stencil
#check Sparse3D.ShiftCount.weights
#print axioms Sparse3D.ShiftCount.weights
#check Sparse3D.ShiftCount.lift_chain
#print axioms Sparse3D.ShiftCount.lift_chain
#check Sparse3D.ShiftCount.cancels_of_mixed
#print axioms Sparse3D.ShiftCount.cancels_of_mixed
#check Sparse3D.ShiftCount.cancellation_of_order
#print axioms Sparse3D.ShiftCount.cancellation_of_order
#check Sparse3D.ShiftCount.inverse_of_order
#print axioms Sparse3D.ShiftCount.inverse_of_order
#check Sparse3D.ShiftCount.heavy_cover
#print axioms Sparse3D.ShiftCount.heavy_cover
#check Sparse3D.ShiftCount.narrow_power
#print axioms Sparse3D.ShiftCount.narrow_power
#check Sparse3D.ShiftCount.obstruction
#print axioms Sparse3D.ShiftCount.obstruction
#check Sparse3D.External.local_min
#print axioms Sparse3D.External.local_min
#check Sparse3D.External.local_lower
#print axioms Sparse3D.External.local_lower
#check Sparse3D.External.packing
#print axioms Sparse3D.External.packing
#check Sparse3D.FiniteArea.finite_area
#print axioms Sparse3D.FiniteArea.finite_area
#check Sparse3D.FiniteArea.InnerLimit.approx
#print axioms Sparse3D.FiniteArea.InnerLimit.approx
#check Sparse3D.FiniteArea.InnerLimit.finite
#print axioms Sparse3D.FiniteArea.InnerLimit.finite
#check Sparse3D.FiniteArea.finite_area_in
#print axioms Sparse3D.FiniteArea.finite_area_in
#check Sparse3D.Slices.finite_sections
#print axioms Sparse3D.Slices.finite_sections
#check Sparse3D.Slices.derivative
#print axioms Sparse3D.Slices.derivative
#check Sparse3D.Slices.fragment_null
#print axioms Sparse3D.Slices.fragment_null
#check Sparse3D.Slices.pure_null
#print axioms Sparse3D.Slices.pure_null
#check Sparse3D.Slices.continuum_null
#print axioms Sparse3D.Slices.continuum_null
#check Sparse3D.Slices.count_components
#print axioms Sparse3D.Slices.count_components
#check Sparse3D.Slices.covered
#print axioms Sparse3D.Slices.covered
#check Sparse3D.Slices.sliced_measure
#print axioms Sparse3D.Slices.sliced_measure
#check Sparse3D.Slices.small_cover
#print axioms Sparse3D.Slices.small_cover
#check Sparse3D.Slices.absolute
#print axioms Sparse3D.Slices.absolute
#check Sparse3D.Slices.reverse_slices
#print axioms Sparse3D.Slices.reverse_slices
#check Sparse3D.Slices.no_pure_part
#print axioms Sparse3D.Slices.no_pure_part
#check Sparse3D.Slices.strong_tangent
#print axioms Sparse3D.Slices.strong_tangent
#check Sparse3D.Slices.crossing
#print axioms Sparse3D.Slices.crossing
#check Sparse3D.Slices.uniform_area
#print axioms Sparse3D.Slices.uniform_area
#check Sparse3D.Slices.inner_null
#print axioms Sparse3D.Slices.inner_null
#check Sparse3D.Slices.inner_strong
#print axioms Sparse3D.Slices.inner_strong

/- Rectifiability and tangents -/
#print Sparse3D.Slices.Rectifiable
#print Sparse3D.Slices.Decomposition
#print Sparse3D.Slices.Approximation
#print Sparse3D.Slices.LowerArea
#check Sparse3D.Slices.strong_littleO
#print axioms Sparse3D.Slices.strong_littleO
#check Sparse3D.Slices.ae_strong_tangent
#print axioms Sparse3D.Slices.ae_strong_tangent
#check Sparse3D.Slices.rect_of_null
#print axioms Sparse3D.Slices.rect_of_null
#check Sparse3D.Slices.lower_inner
#print axioms Sparse3D.Slices.lower_inner
#check Sparse3D.Slices.limit_geometry
#print axioms Sparse3D.Slices.limit_geometry

#print Sparse3D.Blowup.Thin
#print Sparse3D.Blowup.PortInput
#print Sparse3D.Blowup.NormalInput
#print Sparse3D.Blowup.EscapeInput
#print Sparse3D.Blowup.layers
#print Sparse3D.Blowup.Packet
#check Sparse3D.Blowup.propagation_count
#print axioms Sparse3D.Blowup.propagation_count
#check Sparse3D.Blowup.bad_sequence
#print axioms Sparse3D.Blowup.bad_sequence
#check Sparse3D.Blowup.compact_limit
#print axioms Sparse3D.Blowup.compact_limit
#check Sparse3D.Blowup.extract_pair
#print axioms Sparse3D.Blowup.extract_pair
#check Sparse3D.Blowup.Pair.no_flat
#print axioms Sparse3D.Blowup.Pair.no_flat
#check Sparse3D.Blowup.uniform_of_limits
#print axioms Sparse3D.Blowup.uniform_of_limits
#check Sparse3D.Blowup.directed_walk
#print axioms Sparse3D.Blowup.directed_walk
#check Sparse3D.Blowup.Gain.limit
#print axioms Sparse3D.Blowup.Gain.limit
#check Sparse3D.Blowup.directed_ports
#print axioms Sparse3D.Blowup.directed_ports
#check Sparse3D.Blowup.octant
#print axioms Sparse3D.Blowup.octant
#check Sparse3D.Blowup.roll_endpoint
#print axioms Sparse3D.Blowup.roll_endpoint
#check Sparse3D.Blowup.dominant
#print axioms Sparse3D.Blowup.dominant
#check Sparse3D.Blowup.normal_characteristic
#print axioms Sparse3D.Blowup.normal_characteristic
#check Sparse3D.Blowup.characteristic_normals
#print axioms Sparse3D.Blowup.characteristic_normals
#check Sparse3D.Blowup.collar_exists
#print axioms Sparse3D.Blowup.collar_exists
#check Sparse3D.Blowup.packet_scale
#print axioms Sparse3D.Blowup.packet_scale
#check Sparse3D.Blowup.section_escape
#print axioms Sparse3D.Blowup.section_escape
#check Sparse3D.Blowup.order_of_packet
#print axioms Sparse3D.Blowup.order_of_packet
#check Sparse3D.Blowup.inverse_of_packet
#print axioms Sparse3D.Blowup.inverse_of_packet

#print Sparse3D.Front.Rec
#print Sparse3D.Blowup.RowEvolution
#check Sparse3D.Blowup.moment_bound
#print axioms Sparse3D.Blowup.moment_bound
#check Sparse3D.Blowup.sparse_laurent
#print axioms Sparse3D.Blowup.sparse_laurent
#check Sparse3D.Blowup.RowEvolution.row_count
#print axioms Sparse3D.Blowup.RowEvolution.row_count
#check Sparse3D.Front.leading
#print axioms Sparse3D.Front.leading
#check Sparse3D.Front.represent
#print axioms Sparse3D.Front.represent
#check Sparse3D.Front.degree
#print axioms Sparse3D.Front.degree
#check Sparse3D.Front.many
#print axioms Sparse3D.Front.many
#check Sparse3D.Front.cubic
#print axioms Sparse3D.Front.cubic
#check Sparse3D.Front.cubic_rows
#print axioms Sparse3D.Front.cubic_rows


#check Sparse3D.Front.beyond
#print axioms Sparse3D.Front.beyond
#check Sparse3D.Front.normalized
#print axioms Sparse3D.Front.normalized
#check Sparse3D.Front.row_active
#print axioms Sparse3D.Front.row_active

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
