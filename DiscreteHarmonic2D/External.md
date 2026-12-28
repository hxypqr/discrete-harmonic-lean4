# External theorems and internal obligations

The source used for line numbers is Xiyu Hu, *One-sided Liouville and sparse-support rigidity*, discrete-harmonic-revised.tex, 19 November 2026, Section 2. Lean names below are relative to `PlanarHarmonic`.

## Main planar theorem

The theorem `Packet.planar` has no unproved mathematical inputs. `Packet.integrated` proves `IntegratedEstimate` using internal calculations in [Assembly.lean](PlanarHarmonic/Assembly.lean) and its imports. The implications to `ScalarEstimate`, `BoundedPacket`, the contact estimates and the final theorem are also proved. The sum-of-squares identity works on the lattice without invoking an external Fourier theorem. The shell argument inspired by GGM is proved internally. The proof of `Critical.critical_density` uses lattice recurrences and finite differences. The main theorem does not use any of the random-walk inputs below. [RealRadius.lean](PlanarHarmonic/RealRadius.lean) contains the unrestricted real-radius conclusions.

The discussion of prior work, including BLMS and the NPS comparison near line 1371, supplies no Lean hypotheses. The alternating sparse-scale construction at lines 1378–1603, including its complex-analytic estimates, remains outside the verified results. No claim of a dependency audit for an unimplemented proof is intended.

## Simple random walk in the supplementary growth-chain argument

Source checked against [Lawler and Limic, Random Walk, A Modern Introduction, author-hosted text](https://www.math.uchicago.edu/~lawler/srwbook.pdf) ([publisher record](https://doi.org/10.1017/CBO9780511750854)). Page numbers refer to the book's printed pagination. The following three named propositions are in [RandomWalk.lean](PlanarHarmonic/RandomWalk.lean). Each is a statement specialized to the symmetric nearest-neighbor walk on ℤ². The comparison is a reading of the source and a check of mathematical conventions. No formal equivalence with an independent probabilistic formalization is claimed.

| Manuscript use | Source statement | Lean proposition under `RandomWalk` | Verification level |
| --- | --- | --- | --- |
| Lines 1173–1184, potential kernel | §4.4, equation (4.15), p. 86 and Theorem 4.4.4, p. 88 | `PotentialAsymptotic` | Definition and constants checked. The paper's bounded logarithmic error follows in Lean under this proposition. |
| Lines 1173–1184, killed Green function | §4.6, equations (4.27) and (4.28), Proposition 4.6.2(b), p. 97 | `KilledGreen` | Finite-domain identity, exit convention and sign checked. Statement only. |
| Lines 1279–1283, Harnack comparison | §6.3, Theorem 6.3.9, p. 131 | `Harnack` | Geometry, outer boundary and sufficiently large scales checked. The shifted-square application follows in Lean under this proposition. |

### Potential kernel

`transition n z` starts from the point mass at the origin and iterates the four-neighbor average. The series for the potential is the limit of the chronological partial sums of the differences between the return probability and the transition probability to z. Chronological order matters on the bipartite lattice. The first conjunct of `PotentialAsymptotic` requires convergence, so the total Lean limit operator by itself makes no convergence assumption.

For Euclidean length r, the leading term is (2/π) log r and the additive constant is (2γ + log 8)/π. The remainder is bounded by C/r² at large r. The Lean proof `PotentialAsymptotic.logarithmic` changes log r to log(1+r), then bounds the omitted finite box separately, including the origin.

### Green function

The domain D is a finite set of lattice points. The recurrence `killed` requires every site strictly before time n to lie in D. At time n the test function in `green` counts a visit to y in D, while the one in `exitLaw` counts the first exit to z. Immediate exit has time zero. The resulting statement is the exit average of a(z−y) minus a(x−y). Proving the identity or the probabilistic interpretation of these recurrences is not part of the current Lean verification.

### Harnack inequality

In `Harnack`, U is open and connected and K is compact in U. For all sufficiently large integer dilations n, the equation holds at sites x with x/n in U. Nonnegativity extends through the outer vertex boundary. The comparison constant is independent of n and of the field. In `Harnack.transfer`, the field is v+m with v(0) ≤ 0. The open max-norm ball of radius 1/12 and closed ball of radius 1/16 provide a margin. For n ≥ 36 the outer boundary of the former lies in the square of radius ⌊n/9⌋. Lean verifies both inclusions and the absolute bound on the smaller square.

The three external propositions are definitions, never global axioms. The rest of the finite-scale growth-chain argument is not closed. The axiom audit and replay check formal deductions, including deductions with explicit hypotheses. They cannot certify the truth of those hypotheses.
