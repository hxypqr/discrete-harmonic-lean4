# Discrete harmonic functions in dimensions two and three

Lean 4 formalization of Xiyu Hu's *A One-Sided Liouville Theorem and a Critical Sparse-Support Inverse Theorem for Discrete Harmonic Functions*. This development was produced with AI assistance.

| Project | Verified results | Remaining input |
| --- | --- | --- |
| [DiscreteHarmonic2D](DiscreteHarmonic2D/README.md) | The unrestricted planar theorem, with common sign densities, the diagonal sequence and the one-sided Liouville conclusion | No outstanding premises in the main theorem. The growth-chain supplement and the alternating-scale example remain partial. |
| [DiscreteHarmonic3D](DiscreteHarmonic3D/README.md) | Finite-cover classification, support limits, geometry of slices, and the reduction from two-layer propagation to the local inverse theorem | One internal two-layer estimate (`Blowup.Packet`) and seven explicit literature inputs. |

The main two-dimensional results are [common_density and one_sided_liouville](DiscreteHarmonic2D/PlanarHarmonic/RealRadius.lean). Their proofs pass through [Packet.integrated and Packet.planar](DiscreteHarmonic2D/PlanarHarmonic/Assembly.lean). The local energy calculation is explained in [EnergyPlan.md](DiscreteHarmonic2D/EnergyPlan.md). No hypotheses from the supplementary random-walk references are required.

In dimension three [limit_geometry](DiscreteHarmonic3D/Sparse3D/Rectifiable.lean) gives the strong tangent conclusion in relatively open inner windows. [FilterLift](DiscreteHarmonic3D/Sparse3D/FilterLift.lean) derives the covering theorem from the remaining uniform-order assertion. [SectionEscape](DiscreteHarmonic3D/Sparse3D/SectionEscape.lean) now obtains that order from the finite two-layer estimate and seven literature inputs. [FrontCount](DiscreteHarmonic3D/Sparse3D/FrontCount.lean) proves the cubic count for embedded rows. The [2D](DiscreteHarmonic2D/External.md) and [3D](DiscreteHarmonic3D/External.md) reference ledgers separate the literature inputs and the internal steps.

Each directory is an independent Lake project. In either directory, run the following commands with Lean 4.32.1.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run ReplayChecked.lean
```

Each Verification.txt contains the captured theorem statements, axiom checks and kernel replay results. The explicit hypotheses remain part of the statements.
