# Source checks and mathematical interfaces

These statements concern the three-dimensional sparse-support argument in Xiyu Hu's revised manuscript. They use the versions linked below. A source check is a manual comparison. Lean checks applications of the displayed propositions. It does not derive a Lean proposition from the text of a reference. The code introduces no proof constants for these inputs.

## Lattice estimates

See [LatticeInputs](Sparse3D/LatticeInputs.lean) and [FiniteArea](Sparse3D/FiniteArea.lean).

| Input | Source | Specialization and checks |
| --- | --- | --- |
| `External.Extension` | Guadie and Malinnikova, [arXiv:1306.1418](https://arxiv.org/pdf/1306.1418), Proposition 3 | Dimension three, real data, radius N at least one, degree at most 6N(3−1)+1. We require the equation through the closed cube. This uses a buffer in applying the local result. The extension agrees on the full cube and is harmonic on the entire lattice. |
| `External.Wang` | Wang, [arXiv:2608.01673v2](https://arxiv.org/pdf/2608.01673v2), Theorem 1.1 | d = 3, complex-valued harmonic functions, nonzero at the center, K₃ = 2 and δ₃ = 0. The uniform positive lower bound is cN², with upper bound (2N+1)². No degree enters the constant. |

Only one real coordinate of a nonzero complex value needs to be nonzero. Projection, application of extension and comparison with the global minimum are in `local_min`. The lower bound, disjoint packing and the compact net construction are separate checked theorems. The limiting argument uses the actual maps from lattice sites to scaled Euclidean points. `InnerLimit` states the budget and the direction of support approximation needed for the upper bound. Existence of simultaneous limiting subsequences is proved in [TwoLimits](Sparse3D/TwoLimits.lean).

## Coordinate sections

The ambient metric is Euclidean. A coordinate projection has target the real line. The normalization of Hausdorff measure in mathlib uses diameter powers, with H¹ on the line equal to Lebesgue measure. The argument uses one unspecified finite positive coarea constant and never equates H² with normalized Euclidean area.

| Input | Source | Specialization and checks |
| --- | --- | --- |
| `Slices.Coarea` | Esmayli and Hajłasz, [The coarea inequality](https://arxiv.org/pdf/2006.00419), Theorem 1.1 | Finite H² Borel set in Euclidean three-space, one coordinate. Section length is measurable up to completion. The integral is at most a constant times H². Reverse absolute continuity is proved separately. |
| `Slices.Parametrization` | Alberti and Ottolini, [arXiv:1705.09941](https://arxiv.org/pdf/1705.09941), Theorem 4.4 and Remarks 3.2–3.3 | The path covers a compact connected finite-length set. Its speed on [0,1] is twice its length measure. The stated metric derivative uses (3.1) as well as the constant-speed assertion. Extend by constants outside [0,1]. The endpoints are null. |
| `Slices.TangentField` | Bate, [arXiv:1712.07139](https://arxiv.org/pdf/1712.07139), Theorem 2.21(2), Lemma 2.9 and Definition 2.7 | Apply the Euclidean alternative with the identity map, s = 2 and d = 1. Enlarge the discarded H²-null set to a Borel null set. A single line field works for every compact bi-Lipschitz fragment. Only Borel measurability of the three tests that a line has nonzero projection on a coordinate is used. Derivatives are taken along the compact parameter set. |
| `Slices.Decomposition` | P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Theorem 15.6 | A finite H² set has a Borel rectifiable container for its rectifiable part. The remainder is purely unrectifiable. The container may extend beyond the input. |
| `Slices.Approximation` | Mattila, Theorem 15.19, (1) implies (4) | For a finite H² Borel rectifiable set the conical excess tends to zero at almost every point, for some two-plane. Only this part of the approximate tangent statement is used. The strong tangent conclusion is internal. |

[GeometricInputs](Sparse3D/GeometricInputs.lean) and [Rectifiable](Sparse3D/Rectifiable.lean) give the exact types. The two conventions for a Lipschitz parametrization, on a subset or on the whole plane, agree in Euclidean spaces by Lipschitz extension. The reference comparison uses that standard equivalence. The Lean inputs specify the convention separately for each occurrence.

## Remaining internal estimate

[PacketScale](Sparse3D/PacketScale.lean) defines the finite proposition `Sparse3D.Blowup.Packet`. For 4 ≤ N and 10N ≤ R, take a field harmonic through the cube of radius 26R. Let B be a nonempty set of active sites in the cube of radius 21R on two adjacent layers through a chosen site. Every active site on those layers in the cube of radius 22R within coordinate distance 4N+2 of a site in B must also belong to B. The required conclusion is N³ ≤ 32 times the total active count in the cube of radius 26R. This is a weakened consequence of the manuscript's localized two-layer propagation estimate. Its full proof remains open in Lean.

The remaining passage from this estimate to the inverse theorem is formalized in [SectionEscape](Sparse3D/SectionEscape.lean). Its theorem `inverse_of_packet` has precisely the seven cited hypotheses above and the finite estimate as arguments. Directed crossings, compactness, classification of strong tangents and the exclusion of bad scales are proved in the project. The optional higher-dimensional and Zariski-dimension arguments outside this chain are not covered by this source check.

Run `lake env lean Audit.lean` to inspect the definitions, including the internal hypotheses. For the verification record see [Verification.txt](Verification.txt).
