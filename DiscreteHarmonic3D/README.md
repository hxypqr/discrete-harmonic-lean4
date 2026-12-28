# Discrete harmonic functions on the three-dimensional lattice

This project treats the three-dimensional results in Xiyu Hu's manuscript on one-sided Liouville and sparse-support rigidity. It uses the six-neighbour equation on the integer lattice with complex values. The operator and all support sets are explicit. Cubes include both endpoints. A field is defined on the entire lattice, and local hypotheses inspect only the indicated cube and its interior equations.

## Scope

[SectionEscape](Sparse3D/SectionEscape.lean) now derives `Sparse3D.LocalInverse` from seven cited results and **one remaining internal estimate**, `Sparse3D.Blowup.Packet`. The Lean statement of that estimate is in [PacketScale](Sparse3D/PacketScale.lean). A nonempty isolated cluster of active sites on two adjacent coordinate layers must force at least N³/32 active sites in the outer cube. This estimate is still an explicit hypothesis. Consequently the local inverse theorem and the global results depending on it remain conditional. The [reference ledger](External.md) lists the seven other hypotheses.

The following results have no local inverse parameter.

| Result | Lean entry point | Content |
| --- | --- | --- |
| Finite slab identities | [optimal_slab_lift](Sparse3D/SharpSlab.lean) | Given k active offsets x−y, B^k vanishes on the cube of radius r−k and F^k on the cube of radius r−2k. These buffers also cover the case of harmonicity only in the open cube after one layer is removed. |
| Quantitative narrow slab | [narrow_density and narrow_offsets](Sparse3D/Narrow.lean) | For radius L ≥ 256, in a slab of half-width L/128 each active quarter-cube offset contributes at least L²/4 nonzero points in the half-cube. The offset count is bounded by four times the support count divided by L². Here the local equations are assumed through radius L. |
| Finite recurrence zeros | [Zeros](Sparse3D/Zeros.lean), [Lines](Sparse3D/Lines.lean) | A product of k positive-root first differences permits at most k−1 zeros on a finite integer interval containing a nonzero value. This gives at most 2k−1 missing heights and k−1 missing sites per remaining row. |
| Isolation | [isolated_missing](Sparse3D/Missing.lean) | For a chosen plane and d−1 affine factors, a private point and a buffer of 6d layers imply at most (5d−4)(2J+1) missing sites. |
| Counting private points | [Planes](Sparse3D/Planes.lean), [Directions](Sparse3D/Directions.lean) | The estimate holds in all six directions. Disjoint private sets avoid an extra loss for intersections. |
| Global classification from a finite cover | [finite_cover_classification](Sparse3D/Global.lean), [Closure](Sparse3D/Closure.lean) | An irredundant finite cover exists, is unique, and complexifies exactly to the Zariski closure. The support on each plane is Zariski dense. |
| Integer density | [integral_density and tendsto_density](Sparse3D/Density.lean) | For k planes, the count is k(2N+1)² up to an explicit linear error for all sufficiently large N. The ratio tends to k. |
| Algebraic support | [polynomial_bound](Sparse3D/Algebraic.lean) | A nonzero polynomial of total degree d vanishing on the support gives a bound d(2N+1)². A finite plane cover gives such a polynomial. |
| Local-to-global compactness | [UniformCover.global](Sparse3D/Global.lean) | Uniformly bounded plane counts on every finite cube imply one global cover of the same cardinality. |
| Extremizer on one plane | [model_card, m3_upper](Sparse3D/Minimum.lean) | For N ≥ 1 a normalized harmonic example has exactly 2N(2N+1) support points by arranging one missing height. This is optimal on the chosen single plane and yields the same upper bound for the unrestricted minimum. |

## Mixed differences and geometry of limits

The intermediate proposition `ShiftCount.UniformOrder` is a local statement. For each fixed A it asks for one positive M that works for all sufficiently large R and all fields satisfying the stated budget on the outer cube. The operator D is the product over the six directions of identity plus the corresponding diagonal shift. The conclusion is that D iterated M times vanishes on the cube of radius 10R.

* [Interpolation](Sparse3D/Interpolation.lean) uses the finite row and column zero estimates to show that an M by 2M grid determines the central value. Factoring a linear functional through this grid produces universal weights. [FilterLift](Sparse3D/FilterLift.lean) transports the weights through each of the six orientations, commuting the remaining factors and accounting for lost layers. This replaces the Laurent-polynomial division in the manuscript. Theorems `inverse_of_order` and `heavy_cover` use only the uniform order as their unresolved hypothesis.
* [NarrowPower](Sparse3D/NarrowPower.lean) proves the local obstruction at a nonzero high mixed difference. A sufficiently wide buffered cube lying in a narrow characteristic slab forces that power to vanish there. The constants, the count budget and the bounds on the exponent occur in the statement.
* [FiniteArea](Sparse3D/FiniteArea.lean) deduces local finiteness of H² from two lattice references and convergence data. [Continua](Sparse3D/Continua.lean) counts nondegenerate components and decomposes a constant-speed curve into compact bi-Lipschitz pieces up to a length-null set. [Reverse](Sparse3D/Reverse.lean) constructs a finite Borel slice measure and proves reverse absolute continuity by a fivefold covering. The argument in [GeometricInputs](Sparse3D/GeometricInputs.lean) uses a single weak tangent field before choosing the slice direction.
* [Window](Sparse3D/Window.lean) proves the crossing and area estimates from directed paths and section continua. [Rectifiable](Sparse3D/Rectifiable.lean) combines these results in `Slices.limit_geometry`. It obtains rectifiability and the actual supremum estimate o(r) on closed coordinate cubes. The proof of the upgrade from approximate tangency is in [StrongTangent](Sparse3D/StrongTangent.lean).

### From support limits to the local inverse theorem

All entries below are in the namespace `Sparse3D.Blowup`.

1. [BadScale](Sparse3D/BadScale.lean) and [TwoLimits](Sparse3D/TwoLimits.lean) replace a nested sequence of limits by two simultaneous limits. If uniform order fails, choose a sufficiently large bad radius for each increasing order j. The count after j mixed steps is bounded by the old count multiplied by the size of a cube of radius 6j. Choosing R much larger than this factor makes the new volume density tend to zero. The original support limit has an area bound and contains the high-order limit. [CompactLimit](Sparse3D/CompactLimit.lean) proves subsequence extraction on buffered compact cubes.
2. [PortWalk](Sparse3D/PortWalk.lean), [Gain](Sparse3D/Gain.lean) and [Ports](Sparse3D/Ports.lean) prove `directed_ports`. A directed lattice step controls transverse displacement. A directional function with a distance penalty therefore increases in the support limit. Maximizing it on each clopen neighborhood of a point gives a continuum crossing a coordinate interval.
3. [SectionCut](Sparse3D/SectionCut.lean) and [SectionEscape](Sparse3D/SectionEscape.lean) prove `section_escape` from `Packet`. A component trapped in the interior gives a clopen piece of the coordinate section. Compactness gives a collar with no points on nearby sections. On two adjacent lattice layers the collar isolates an active cluster. Taking N proportional to R contradicts vanishing volume density by [packet_scale](Sparse3D/PacketScale.lean) and the finite estimate.
4. [Octant](Sparse3D/Octant.lean) proves two-sided octant propagation using a two-index table of shift sums. [NormalMotion](Sparse3D/NormalMotion.lean) and [Normal](Sparse3D/Normal.lean) show that every strong tangent plane has one of the six characteristic directions. Normals with three nonzero entries are excluded by the octant argument. A unique largest absolute entry is excluded by a directed walk.
5. [CharacteristicLimit](Sparse3D/CharacteristicLimit.lean) and [UniformByLimits](Sparse3D/UniformByLimits.lean) turn flatness into a narrow integer slab in the original lattice. At any interior point of the high-order limit this would force the high power to vanish nearby. Rectifiability gives flatness almost everywhere on the original limit. The high-order limit has positive area near its central point, yielding the contradiction. The final theorems are `order_of_packet` and `inverse_of_packet`.

## Random shifts and extraction of exact planes

The [filter proof](Sparse3D/Cancellation.lean) shifts the remaining geometric question from finding planes to proving cancellation for a finite family of translation operators. For each orientation the factor has constant coefficient 1 and arbitrary scalar weights on the shifts

    a(2s+1)d + b(t+1)h,   1 ≤ a ≤ M, 1 ≤ b ≤ 2M, 0 ≤ s,t < H.

Here d is the signed diagonal, h is the third coordinate direction, and each of the six orientations has its own pair of independently chosen parameters. The formula uses H = floor(R/(1000M)). Here H counts the allowed odd shifts, so their maximum is 2H−1. This adjusts the manuscript's parameter range and keeps all possible displacements inside the 12MH buffer proved in the code. The weights may depend on the parameter choices. They must work on the whole cube simultaneously.

1. [chain_support](Sparse3D/Filters.lean) expands the action of a product by induction, retaining the contribution from the empty choice. Cancellation at a nonzero site forces a nonempty sum of the displayed shifts to land on a nonzero site in the double cube.
2. [mixed_decode](Sparse3D/Seeds.lean) proves directly for all six orientations that, after freezing the other coordinates, three independent parameters of a mixed term can be recovered from the landing site. A singleton term determines two parameters. The argument includes the signs and odd-index restriction.
3. [cubic_or_plane](Sparse3D/Shift.lean) counts the full finite choice space. If every seed has a successful term among at most B terms and the target set is Y, either H³ ≤ B|Y| or one characteristic plane through the original point contains at least H²/B sites of Y.
4. [extract](Sparse3D/Extract.lean) selects every qualifying plane and bounds their total number by summing disjoint slices of each orientation. [cover_from_cancellation](Sparse3D/Cancellation.lean) combines these results, with a quantitative witness bound for every selected plane, without using harmonicity.

The three conclusions below follow by applying `ShiftCount.consequences` to `ShiftCount.cancellation_of_order`. The latter theorem establishes the cancellation identity from `ShiftCount.UniformOrder`.

## Consequences that use LocalInverse

* [global_equivalence](Sparse3D/Global.lean) proves the equivalence of quadratic growth along an unbounded subsequence, a finite global characteristic plane cover, and proper algebraic support. The only direction requiring the local theorem is the passage from sparse counts to global covering.
* [sharp_count](Sparse3D/Threshold.lean) gives at most floor(A/3480) planes and at most C(A)R missing points. The constant uses the original ratio of cube radii 30 to 1 and the exact section area. The proof first tiles the outer cube, then removes planes that have no private point while retaining a controlled buffer.
* [m3_limit](Sparse3D/Limit.lean) gives the sharp limit 1 for m₃(N)/(2N+1)². It uses just the qualitative local theorem, without assuming any statement about private witnesses, sharp plane counts or the minimum support.

## Inside the packet estimate

[RowEvolution](Sparse3D/RowEvolution.lean) proves divisibility by (1+T)^(n−j) at front deficit j. [SparseMoments](Sparse3D/SparseMoments.lean) and [LaurentOrder](Sparse3D/LaurentOrder.lean) turn this into a strict lower bound of n−j+1 on the number of monomials of a nonzero row.

[FrontDegree](Sparse3D/FrontDegree.lean) replaces the formal Laurent series expansion by finite differences. For a normalized recurrence over a characteristic-zero field the j-th difference is A^j c, where A is the first subdiagonal and c the leading initial coefficient. [FrontNormalize](Sparse3D/FrontNormalize.lean) derives this recurrence from the Laurent rows after mapping into a field and choosing an inverse for the signed leading factor. Newton interpolation on the tail gives a polynomial of exact degree j when Ac is nonzero. [FrontCount](Sparse3D/FrontCount.lean) counts active heights, then disjoint lines. Its theorem `Front.cubic_rows` gives N³ ≤ 32 |S| when the normalized coefficients detect nonzero Laurent rows and the monomials inject into S. To finish `Packet` one must realize these data from the isolated lattice cluster, including the choice of orientation and finite propagation across the buffer.

## Changes of argument

In the slab, applying the eastward shift sum eliminates the smallest active offset. The westward sum eliminates the largest. Both sums preserve harmonicity on the smaller cube. Recursing on the number of remaining offsets proves the vertical identity without a spectral interpolation argument. Along any line a weakly alternating sequence of n+1 real samples forces n alternating samples of the weighted first difference. Iterating this discrete Rolle argument proves the finite zero bound even with repeated roots.

The three modules Basic, Recurrence and CharacteristicPlane adapt the author's existing Z3Rigidity development to the new namespace and toolchain. The earlier project's algebraic geometry and growth interfaces are not imported. All other modules here are new. This is an AI-assisted Lean development.

## Verification

Lean 4.32.1 and the corresponding mathlib release are pinned. From this directory run the following commands.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run ReplayChecked.lean
```

On PowerShell, `./Verify.ps1 -FetchCache` runs the same checks. Local verification used the cached copy of the pinned dependencies via a Lake package override. The standalone manifest uses Git dependencies. The replay program rejects additional axioms and unexpected unsafe declarations, omits generated executable recursion helpers, and checks the logical declarations again in an environment importing only mathlib. Axiom inspection alone does not discharge the explicit local inverse hypothesis.
