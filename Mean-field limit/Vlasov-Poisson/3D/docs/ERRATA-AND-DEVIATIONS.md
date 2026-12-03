# Errata and deviations

This record counts entries, not occurrences. It uses *erratum* for a verified error in the mathematical source, not for a fixed convention, an explicit interpretation, or a supporting argument supplied by the formal proof. No mathematical errata are asserted. The main declarations use only the standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`.

| Source | Mathematical errata | Deviations |
| --- | ---: | ---: |
| *Terminal field tests for the three-dimensional Coulomb mean-field limit with vanishing velocity diffusion*, November 30, 2026 | 0 | 4 |
| R. T. Glassey, *The Cauchy Problem in Kinetic Theory*, SIAM 1996, Ch. 4, Eq. (4.1) and Thm. 4.1.1 | 0 | 1 |
| R. Bañuelos, *Lectures in Analysis*, July 2020, Thm. 7.2 | 0 | 1 |

## Terminal field tests

1. **Theorems 1.1 and 6.1, diffusion and constants.** Positive diffusion is explicit; the thresholds and rate constants are fixed before quantification over diffusion sequences. The code fixes the mollifier convention in the proof rather than adding a statement parameter. Eventual bounds are stated for each family of particle systems under consideration.
2. **Theorems 1.1 and 6.1, solution classes and carriers.** Global collision-free existence and pathwise uniqueness are explicit under standard launch. The original four statements take the specified classical solution and characteristic flow as inputs. Their end-to-end counterparts construct both and assert uniqueness in their stated classes. The phase-space and path-space metric carriers, the Brownian filtration and the measure conventions are explicit. The force is totalized to zero at the origin in Lean; the particle law is collision-free almost surely.
3. **Corollary 1.2.** The two diffusion regimes are separate declarations; each retains all conclusions of Theorem 1.1.
4. **Theorem 6.1, proof.** The formal proof makes the passage to the subsequence in the square-root window explicit by extending the diffusion sequence off the chosen indices and merging the estimates, rather than invoking a full-sequence theorem directly on a subset.

## Glassey, Chapter 4

1. **Equation (4.1) and Theorem 4.1.1.** The formalized version used here covers the repulsive sign, uniqueness in the explicit classical locally supported class, and bounded velocity support on each finite horizon. It does not claim the printed polynomial growth bound or the gravitational case. Applying it to $4\pi f_0$ and dividing the resulting density by $4\pi$ gives the Coulomb normalization in the main results. See [the formal classical result](../TerminalFieldCoulomb/Frozen/GlasseyThm411Plasma.lean) and [its rescaled statement](../TerminalFieldCoulomb/Frozen/ExistsUniqueClassicalVP.lean). The end-to-end proofs consume the internal proof through the rescaled declaration, rather than assuming the book theorem.

## Bañuelos, Theorem 7.2

1. **Multiplier representation.** The concrete operator class theorem and its companion formalize the printed bounded $L^p$ convolution estimate with the $p-1$ bound for $p\ge2$. For the Coulomb application, the development uses the corresponding multiplier realization and explicitly records the test-function agreement and norm control. See [the operator class](../TerminalFieldCoulomb/Banuelos/Thm72Class.lean) and [the companion declarations](../TerminalFieldCoulomb/Banuelos/Thm72Companion.lean). [The July 2020 notes](https://www.math.purdue.edu/~banuelos/Lectures/BanuelosAnalysis.pdf) are cited at that URL for reference.

Changes to vendored support code are documented separately in [Third-party material](../THIRD-PARTY.md).

