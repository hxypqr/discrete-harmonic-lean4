# Discrete harmonic functions in dimensions two and three

Partial Lean 4 formalization of Xiyu Hu's *A One-Sided Liouville Theorem and a Critical Sparse-Support Inverse Theorem for Discrete Harmonic Functions*. This development was produced with AI assistance.

| Project | Verified results | Remaining input |
| --- | --- | --- |
| [DiscreteHarmonic2D](DiscreteHarmonic2D/README.md) | One-shell bounds, polynomial-growth Liouville theorem, contact estimates | Oscillation estimate for the unrestricted planar theorem |
| [DiscreteHarmonic3D](DiscreteHarmonic3D/README.md) | Slab identities, finite-cover classification, shift counting | Derive uniform filter cancellation from local sparsity |

Each directory is an independent Lake project. In either directory, run the following commands with Lean 4.32.1.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run ReplayChecked.lean
```

Each Verification.txt contains the captured theorem statements, axiom checks and kernel replay results. The explicit hypotheses remain part of the statements.
