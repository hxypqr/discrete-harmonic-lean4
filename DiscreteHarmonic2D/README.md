# Planar discrete harmonic functions

This Lean 4 development addresses Section 2 of Xiyu Hu's *One-sided Liouville and sparse-support rigidity* manuscript (`discrete-harmonic-revised.tex`, 19 November 2026). The main definitions use the actual lattice ℤ × ℤ. Harmonicity is the four-neighbor equation on every lattice point. Both signs are counted with strict inequalities on the same centered square. The cardinality is proved to be (2R + 1)².

## Verified results

* `Harmonic.constant_of_bounded` proves that every bounded harmonic function is constant. The proof uses an exponential weight and an iterated lattice energy inequality.
* `polynomial_density` gives simultaneous sign density for every nonconstant harmonic function of any fixed polynomial growth order d. The positive constant is uniform over all functions of this order, including all growth prefactors. The proof does not use the Fourier classification of polynomial-growth functions. `polynomial_one_sided` gives the corresponding one-sided Liouville theorem. The constants in these two theorems can depend on d.
* `single_shell` and `shell_closed` give the one-shell growth estimate with explicit constants. For integer r ≥ 128 and at most r²/256 negative points, one can advance by k with r/32 ≤ k ≤ r/8 at cost exp(67k). The argument also covers a zero starting maximum.
* `sparse_threshold_type` bounds growth by M exp(140 |x|₁) if the two threshold sets fail to have density at least 1/4096 on arbitrarily large common squares. The deficient sign can change at every radius.
* `Characters.ZeroAt.critical` and `Characters.real_torus_jacobian` give the degeneracy criterion and exact Jacobian identity for the real torus symbol. [Characters](PlanarHarmonic/Characters.lean) also treats existence and pairing of the two characters.
* `planar_of_detection` proves the full global implication from a **single remaining local detection estimate**. It includes the limsup, a strictly increasing sequence for the thresholds −j and j, and the one-sided Liouville implication. The constants are then independent of the function and of any growth order.
* `planar_of_oscillation` goes further. It supplies the detection step from an oscillation estimate for **one normalized tilted solution**. The choice of contacts, the comparison between contacts, their spatial distribution, the center multiplicity bound and all sign-count transfers are proved.

## Remaining input for the unrestricted theorem

Read `Detection` in [Detection.lean](PlanarHarmonic/Detection.lean). It asks for fixed d > 0 and integers B ≥ 12, D ≥ 1. For a harmonic function v, an integer s and 0 < p ≤ 140 with ps ≥ B, assume |v(x)| ≤ m exp(p |x|₁) on the square of radius Ds. If some |x|₁ ≤ s has |v(x)| > m exp(ps/4), then at least a fraction d of that larger square must satisfy v < 0. This is an origin-centered, globally harmonic case of the manuscript's uniform local detection lemma. Euclidean distance in the article can be replaced with taxicab distance here by enlarging the upper slope and q by an absolute factor.

The proof of `planar_of_oscillation` uses the more local input `Oscillation` in [Normalized](PlanarHarmonic/Normalized.lean). Here g(0) has modulus one, g obeys the exact tilted four-neighbor equation, and |g(z)| ≤ exp(p |z|²/(32s)) on the square of radius s. The tilt has taxicab size between p/256 and 8p. For fixed constants η > 0 and K, the missing assertion asks for a common integer L between 1 and s, depending on p and s. Each such g must satisfy one of the following alternatives.

* There are at least ηs² negative points in the diamond of radius s.
* There are at least ηL² negative points in the diamond of radius L. Each of the four quadrants contains a witness in the square of radius s with both coordinates of absolute value at least 4L, squared Euclidean norm at most KL² and modulus at least exp(−p KL²/(32s)).

Uniform packet estimates and real-character row estimates are still needed to establish this assertion. The unrestricted result therefore remains conditional. The later quantitative growth-chain results and alternating sparse-scale construction are outside the current scope.

## Proof guide

The shell argument selects disjoint adjacent pairs strictly before the midpoint on each reflected diagonal. A discrete Rolle inequality and a monic nodal polynomial give the one-sided extrapolation directly from kth forward differences. This avoids estimating the condition number of a Vandermonde matrix. The same difference recursion, stopped on the two boundary layers, controls the interior. Advancing the four caps uses the equation at the previous lattice point. See [Rolle](PlanarHarmonic/Rolle.lean), [Rows](PlanarHarmonic/Rows.lean), [Thin](PlanarHarmonic/Thin.lean), [Interior](PlanarHarmonic/Interior.lean), [Symmetry](PlanarHarmonic/Symmetry.lean), and [Caps](PlanarHarmonic/Caps.lean).

For slow growth, iterated averaging of 4u² + k|u(x+h) − u(x)|² gives a first-difference estimate on exponential envelopes. A rational radial barrier transports a high plateau to the origin and forces a peak with opposite sign. Two small translated squares then give a lower bound on the actual cardinalities. A dyadic comparison of the envelope constants suffices for polynomial growth. See [Energy](PlanarHarmonic/Energy.lean), [Gradient](PlanarHarmonic/Gradient.lean), [Barrier](PlanarHarmonic/Barrier.lean), [Slow](PlanarHarmonic/Slow.lean) and [Polynomial](PlanarHarmonic/Polynomial.lean).

Finally [Shell](PlanarHarmonic/Shell.lean), [Detection](PlanarHarmonic/Detection.lean), [Global](PlanarHarmonic/Global.lean) and [Main](PlanarHarmonic/Main.lean) prove the global reduction. Iteratively halving the slope under failure of the sign conclusion gives exponential envelopes at every positive slope. The near-maximizers then lie within a bounded multiple of the reciprocal slope, where the slow-growth argument applies.

[Contact](PlanarHarmonic/Contact.lean) maximizes a Gaussian-weighted modulus on a finite square for every integer center in a smaller square. At each selected site y, the taxicab distance to its center lies between s/16 and 128s. [Tilt](PlanarHarmonic/Tilt.lean) proves the normalization and tilted equation, then derives the directional comparison from the four witnesses. Two contacts contributing the same negative point have centers within O(KL). [Packing](PlanarHarmonic/Packing.lean) double-counts these incidences, eliminating continuous covering or measurable-selection requirements. [Local](PlanarHarmonic/Local.lean) and [Normalized](PlanarHarmonic/Normalized.lean) assemble the detection and global conclusions.

## Reproduction

Use Lean 4.32.1 and the pinned mathlib revision in the manifest.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The local build uses a path override for the cached pinned dependency. The audit prints both theorem types and their axiom dependencies. The status of a local hypothesis is read from the type itself.
