import Lean
import Lean.Replay

/-! Replay all project declarations together into a mathlib-only environment. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{module := `Sparse3D}] {} 0
  let mut pending : Std.HashMap Name ConstantInfo := {}
  let mut modules : Nat := 0
  let mut helpers : Nat := 0
  for mod in project.header.moduleNames, data in project.header.moduleData do
    unless (`Sparse3D).isPrefixOf mod do continue
    modules := modules + 1
    for key in data.constNames do
      let some decl := project.find? key | throw (IO.userError s!"Cannot retrieve {key}")
      if (decl.isUnsafe || decl.isPartial) && key.toString.endsWith "._unsafe_rec" then
        -- The compiler adds executable recursion helpers. As in Lean.Replay,
        -- these are outside the logical environment used to check proofs.
        helpers := helpers + 1
        IO.println s!"Generated recursion helper {key}"
        continue
      if decl.isUnsafe || decl.isPartial || decl.isAxiom then
        throw (IO.userError s!"Unexpected declaration {key} (unsafe {decl.isUnsafe}, partial {decl.isPartial}, axiom {decl.isAxiom})")
      pending := pending.insert key decl
  let goal := `Sparse3D.finite_cover_classification
  for endpoint in #[`Sparse3D.slab_lift,
      `Sparse3D.Zeros.vanishes,
      `Sparse3D.Zeros.zero_count,
      `Sparse3D.Lines.column_zeros,
      `Sparse3D.Lines.row_zeros,
      `Sparse3D.rectangle_missing,
      `Sparse3D.stack_missing,
      `Sparse3D.narrow_density,
      `Sparse3D.narrow_offsets,
      `Sparse3D.Form.raise_order,
      `Sparse3D.plane_tangent,
      `Sparse3D.mixed_B,
      `Sparse3D.isolate_recursions,
      `Sparse3D.isolated_missing,
      `Sparse3D.isolated_count,
      `Sparse3D.section_card,
      `Sparse3D.private_lower,
      `Sparse3D.family_lower,
      `Sparse3D.family_upper,
      `Sparse3D.normalized_single_plane_lower,
      `Sparse3D.model_card,
      `Sparse3D.m3_upper,
      `Sparse3D.m3_attained,
      `Sparse3D.integral_density,
      `Sparse3D.tendsto_density,
      `Sparse3D.Algebraic.polynomial_bound,
      `Sparse3D.Algebraic.closure_eq,
      `Sparse3D.Algebraic.unique_cover,
      `Sparse3D.UniformCover.global,
      `Sparse3D.proper_sparse,
      `Sparse3D.finite_cover_classification,
      `Sparse3D.stable_subfamily,
      `Sparse3D.centered_lower,
      `Sparse3D.Sharp.count_estimate,
      `Sparse3D.global_equivalence,
      `Sparse3D.m3_limit,
      `Sparse3D.sharp_count,
      `Sparse3D.optimal_slab_lift,
      `Sparse3D.vertical_sharp] do
    unless pending.contains endpoint do throw (IO.userError s!"Missing endpoint {endpoint}")
  IO.println s!"Replaying {pending.size} logical declarations from {modules} modules, excluding {helpers} generated helpers."
  let base ← importModules #[{module := `Mathlib}] {} 0
  for (name, _) in pending do
    if (base.toKernelEnv.find? name).isSome then throw (IO.userError s!"Already present {name}")
  let checked ← base.replay pending
  let kernel := checked.toKernelEnv
  for (name, original) in pending do
    let some rebuilt := kernel.find? name | throw (IO.userError s!"Missing after replay {name}")
    unless rebuilt.type == original.type do throw (IO.userError s!"Changed type after replay {name}")
  IO.println s!"Kernel replay into mathlib succeeded, including {goal}."
