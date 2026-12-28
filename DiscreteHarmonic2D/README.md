# Planar discrete harmonic functions

This Lean 4 development addresses Section 2 of Xiyu Hu's *One-sided Liouville and sparse-support rigidity* manuscript (`discrete-harmonic-revised.tex`, 19 November 2026). The main definitions use the actual lattice ℤ × ℤ. Harmonicity is the four-neighbor equation on every lattice point. Both signs are counted with strict inequalities on the same centered square. The cardinality is proved to be (2R + 1)².

**The planar main theorem is proved without mathematical hypotheses from other papers.** The statement uses the ordinary four-neighbor equation on the whole lattice. The constant is chosen before the function and both thresholds. No growth restriction is imposed. This is an AI-assisted development.

| Unconditional theorem | Statement |
| --- | --- |
| [Packet.planar](PlanarHarmonic/Assembly.lean) | A common positive lower bound for the limsup of the smaller sign density, a single increasing sequence of squares for both tails at levels −j and j, and the one-sided Liouville conclusion. |
| [common_density](PlanarHarmonic/RealRadius.lean) | The same limsup over real radii. The lemma `square_floor` identifies the actual lattice points of the closed square for all R ≥ 0. |
| [one_sided_liouville](PlanarHarmonic/RealRadius.lean) | Some absolute ε strictly between zero and one works for every real harmonic function nonnegative at a fraction at least 1−ε of every sufficiently large centered square. |

The assertions correspond to the manuscript theorem labelled `pl:main`. The proof also gives the stronger threshold c on the extracted sequence where the manuscript uses c/2. The supplementary growth-chain argument and alternating sparse-scale example are separate and incomplete.

## Proof components

* `Harmonic.constant_of_bounded` proves that every bounded harmonic function is constant. The proof uses an exponential weight and an iterated lattice energy inequality.
* `polynomial_density` gives simultaneous sign density for every nonconstant harmonic function of any fixed polynomial growth order d. The positive constant is uniform over all functions of this order, including all growth prefactors. The proof does not use the Fourier classification of polynomial-growth functions. `polynomial_one_sided` gives the corresponding one-sided Liouville theorem. The constants in these two theorems can depend on d.
* `single_shell` and `shell_closed` give the one-shell growth estimate with explicit constants. For integer r ≥ 128 and at most r²/256 negative points, one can advance by k with r/32 ≤ k ≤ r/8 at cost exp(67k). The argument also covers a zero starting maximum.
* `sparse_threshold_type` bounds growth by M exp(140 |x|₁) if the two threshold sets fail to have density at least 1/4096 on arbitrarily large common squares. The deficient sign can change at every radius.
* `Characters.ZeroAt.critical` and `Characters.real_torus_jacobian` give the degeneracy criterion and exact Jacobian identity for the real torus symbol. [Characters](PlanarHarmonic/Characters.lean) also treats existence and pairing of the two characters.
* `planar_of_detection` proves the full global implication from a local detection estimate. It includes the limsup, a strictly increasing sequence for the thresholds −j and j, and the one-sided Liouville implication. The constants are then independent of the function and of any growth order.
* `planar_of_oscillation` goes further. It supplies the detection step from an oscillation estimate for **one normalized tilted solution**. The choice of contacts, the comparison between contacts, their spatial distribution, the center multiplicity bound and all sign-count transfers are proved.
* `Critical.critical_density` proves the full negative-point count near the real-character curve, and also on its nonspectral side. This result has no unproved analytic hypothesis.
* `Packet.planar_of_bounded_packet` now reduces the unrestricted theorem to one local approximation problem on a uniformly bounded square. The reduction includes the frequency lower bound, the sign count and all four directional witnesses.
* `Packet.planar_of_scalar` derives that local approximation from bounds on two scalar centered sums. `Packet.planar_of_integrated` also derives the result from rectangular sum bounds.
* `Coercivity.local_estimate` proves a local squared-norm bound for both cosine errors with an explicit constant. Its proof includes the multiplier inequality, the local energy identity and the discrete cutoff construction.

## The local wave approximation

The internal implication passes through a bounded-box statement. Read [BoundedPacket](PlanarHarmonic/BoundedPacket.lean) for the precise internal estimate. For every gap ε > 0 it asks for an integer C ≥ 14. Take R ≥ C and a tilt (u,b) with (|u|+|b|)R ≥ C, |u|+|b| ≤ 1120 and both strict inequalities

$$
|u|+ε < \operatorname{arcosh}(2+\cosh b), \qquad
|b|+ε < \operatorname{arcosh}(2+\cosh u).
$$

Suppose |g(0)| = 1, the tilted four-neighbor equation holds on ℤ², and |g| ≤ exp(1/16) on the centered square of radius R. The local approximation asks for a real wave A cos(φ + iθ + jψ) with frequency at a zero of the tilted symbol and uniform absolute error at most 1/100 on the square of radius 14⌊R/C⌋. The assertion is a sufficient condition, with no claim that it is necessary. It is not an external theorem.

`Packet.choose_radius` and `Packet.BoundedPacket.frozen` implement the choice R = ⌊√(s/p)⌋ in the Gaussian envelope. All scale comparisons and integer rounding are proved. [Frozen](PlanarHarmonic/Frozen.lean) then controls the frequency. [Packet](PlanarHarmonic/Packet.lean) proves the finite oscillation and geometric steps. At the other tilts [CriticalTilt](PlanarHarmonic/CriticalTilt.lean) supplies the large-scale sign count directly. The two branches recover the earlier `Oscillation` input in [Normalized](PlanarHarmonic/Normalized.lean).

The quantitative growth-chain supplement and the alternating sparse-scale construction are incomplete. See [External.md](External.md) for the source comparison and the independent formalization of the random-walk statements used in the supplement.

## Proof guide

The shell argument selects disjoint adjacent pairs strictly before the midpoint on each reflected diagonal. A discrete Rolle inequality and a monic nodal polynomial give the one-sided extrapolation directly from kth forward differences. This avoids estimating the condition number of a Vandermonde matrix. The same difference recursion, stopped on the two boundary layers, controls the interior. Advancing the four caps uses the equation at the previous lattice point. See [Rolle](PlanarHarmonic/Rolle.lean), [Rows](PlanarHarmonic/Rows.lean), [Thin](PlanarHarmonic/Thin.lean), [Interior](PlanarHarmonic/Interior.lean), [Symmetry](PlanarHarmonic/Symmetry.lean), and [Caps](PlanarHarmonic/Caps.lean).

For slow growth, iterated averaging of 4u² + k|u(x+h) − u(x)|² gives a first-difference estimate on exponential envelopes. A rational radial barrier transports a high plateau to the origin and forces a peak with opposite sign. Two small translated squares then give a lower bound on the actual cardinalities. A dyadic comparison of the envelope constants suffices for polynomial growth. See [Energy](PlanarHarmonic/Energy.lean), [Gradient](PlanarHarmonic/Gradient.lean), [Barrier](PlanarHarmonic/Barrier.lean), [Slow](PlanarHarmonic/Slow.lean) and [Polynomial](PlanarHarmonic/Polynomial.lean).

Finally [Shell](PlanarHarmonic/Shell.lean), [Detection](PlanarHarmonic/Detection.lean), [Global](PlanarHarmonic/Global.lean) and [Main](PlanarHarmonic/Main.lean) prove the global reduction. Iteratively halving the slope under failure of the sign conclusion gives exponential envelopes at every positive slope. The near-maximizers then lie within a bounded multiple of the reciprocal slope, where the slow-growth argument applies.

[Contact](PlanarHarmonic/Contact.lean) maximizes a Gaussian-weighted modulus on a finite square for every integer center in a smaller square. At each selected site y, the taxicab distance to its center lies between s/16 and 128s. [Tilt](PlanarHarmonic/Tilt.lean) proves the normalization and tilted equation, then derives the directional comparison from the four witnesses. Two contacts contributing the same negative point have centers within O(KL). [Packing](PlanarHarmonic/Packing.lean) double-counts these incidences, eliminating continuous covering or measurable-selection requirements. [Local](PlanarHarmonic/Local.lean) and [Normalized](PlanarHarmonic/Normalized.lean) assemble the detection and global conclusions.

### A discrete proof for critical tilts

After reflections and coordinate exchange, set H = arcosh(2+cosh b) and a = exp(−H). Introduce

$$
x_{i,j}=(-1)^j e^{(u-H)i}g(i,j), \qquad
y_{i,j}=\frac{x_{i,j}-a x_{i-1,j}}{1-a}.
$$

[CriticalTilt](PlanarHarmonic/CriticalTilt.lean) proves that the two new rows are convex combinations of the preceding rows. Two neighboring outputs share an input with uniformly positive weight. In [CriticalMix](PlanarHarmonic/CriticalMix.lean), the loss in squared norm therefore controls a tangential difference. Iteration yields exponential damping of higher differences. [CriticalRows](PlanarHarmonic/CriticalRows.lean) propagates a lower bound to disjoint row pairs. Too few negative values on one of the selected rows would force a large high difference by the discrete Rolle lemma, contradicting that damping. This proof requires no analytic interpolation, Fourier inversion or Jensen formula.

### Regular tilts

`Packet.trough_count` uses exact finite trigonometric sums. When L|sin θ| ≥ 100, at least L/8 of L consecutive cosine values are at most −1/8, uniformly in phase. `Packet.lower_frequency` supplies a lower bound on one of the two coordinate sines. A single sufficiently accurate wave then yields both the inner sign count and the four witnesses for the contact comparison. Independently, [SymbolControl](PlanarHarmonic/SymbolControl.lean) bounds each squared cosine displacement from a characteristic frequency by the squared modulus of half the symbol, even when a tilt component vanishes. This last estimate is relevant to the scalar problem below.

### From local scalar errors to a real wave

The main new reduction is `Packet.planar_of_scalar`. For each regular gap ε, the intermediate statement `Packet.ScalarEstimate` asks for a constant D ≥ 16. Interchange the axes so |u| ≤ |b|, and use a characteristic frequency (θ,ψ) with |sin ψ| ≤ |sin θ| ≤ |sinh b|. Write t = |sin θ|. The frequency exists by [Mode](PlanarHarmonic/Mode.lean). Let Cₖ denote the half-sum of a field's two neighbors in coordinate k. For a tilted solution g bounded in modulus by M in the taxicab diamond of radius 4r, with tr ≥ D, the desired estimate on the diamond of radius 2r is

$$
\max\{|(C_1-\cos\theta)g|, |(C_2-\cos\psi)g|\}
\le D t M /r.
$$

All steps from this estimate to the bounded-square approximation are checked. [March](PlanarHarmonic/March.lean) uses strides of length two to bound the centered first difference by 16tM on an inner diamond. The argument also works when the first cosine is close to −1. [Transport](PlanarHarmonic/Transport.lean) converts scalar errors into one-step rotation errors of the pair consisting of g and its first centered difference divided by sin θ. The tilted equation and the imaginary part of the symbol give the second coordinate update. [Propagation](PlanarHarmonic/Propagation.lean) projects the pair onto a rotating direction along a lattice path, without multiplying errors by a factor at every step. [Scalar](PlanarHarmonic/Scalar.lean) supplies the nested radii, lower-frequency estimates, constants, and coordinate swap.

### Proof by finite sums

[Rectangle](PlanarHarmonic/Rectangle.lean) proves `Packet.IntegratedEstimate.scalar`. This gives another sufficient condition for the same result. Write q = ⌊r/4⌋ and f for either scalar error above. The rectangular sum for f adds the ℓ¹ size of its pair to 2q times the ℓ¹ size of its vertical rotation error, over a q-by-q rectangle. The first required bound is D t M q. For (C₁−cos θ)f on the same rectangle and on its translate one site to the right the required bound is D t² M. The smaller side length q leaves a margin inside the diamond of radius 4r.

The implication from these three sums to a pointwise bound follows by averaging one-dimensional projections twice. The horizontal rotation error uses only the first cosine error and its translate. The vertical averaging avoids division by sin ψ, which can vanish. The resulting bound for f is 14 D t M /q, hence at most 112 D t M /r in the range used in the proof.

The local ℓ² estimate is now proved in [LocalCosine](PlanarHarmonic/LocalCosine.lean). For every positive integer n, each squared cosine error summed on the diamond of radius s is at most an explicit factor times the squared field summed on the diamond of radius s + 4n + 4. [Multiplier](PlanarHarmonic/Multiplier.lean) proves the underlying sharp multiplier bound by a real-space sum of squares. [SiteEnergy](PlanarHarmonic/SiteEnergy.lean), [Commutator](PlanarHarmonic/Commutator.lean), and [Smooth](PlanarHarmonic/Smooth.lean) supply the energy identity, the product estimate and compact cutoffs.

[Collar](PlanarHarmonic/Collar.lean) chooses one K for each regularity gap. [Iterate](PlanarHarmonic/Iterate.lean) applies the estimates on nested diamonds. [RectTotal](PlanarHarmonic/RectTotal.lean) controls each rectangle, including both components of the rotation error. [Assembly](PlanarHarmonic/Assembly.lean) proves `Packet.integrated` with a constant chosen before the radius. Applying `planar_of_integrated` to this proof yields `Packet.planar` with no estimate left as an argument. See [EnergyPlan.md](EnergyPlan.md) for the calculation.

## Reproduction

Use Lean 4.32.1 and the pinned mathlib revision in the manifest.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run ReplayChecked.lean
```

The local build uses a path override for the cached pinned dependency. The audit prints both theorem types and their axiom dependencies. The status of a local hypothesis is read from the type itself. The audit examines all project declarations, including private lemmas. The replay checks them in a fresh mathlib environment and compares their types, excluding only compiler-generated executable recursion helpers. See [Verification.txt](Verification.txt) for the recorded output.
