# The 3D Coulomb mean-field limit with vanishing velocity diffusion

A Lean 4 formalization of convergence from particles interacting through the **uncut, repulsive Coulomb force** to the classical Vlasov–Poisson equation in three spatial dimensions. The noise acts on particle velocities and tends to zero as the number of particles grows. The stronger theorem reaches the window in which the logarithmic distance from the scale $N^{-2/3}$ grows as a cube root of $\log N$, rather than a square root.

For independent initial particles with a nonnegative, compactly supported $C^1$ probability density, the formal results give global collision-free particle dynamics and pathwise uniqueness for each positive diffusion in scope. On each fixed finite time interval they give expected uniform-in-time $W_1$ convergence of the empirical phase-space measure and expected squared $W_2$ convergence of the empirical path measure, using the supremum path metric. The quantitative bound applies to the path measure and to the expected squared supremum error of a tagged particle against the characteristic started at that particle's initial state. The end-to-end theorems construct the classical Vlasov–Poisson solution and its characteristic flow and prove uniqueness in the stated classes; neither is an external well-posedness assumption.

## Find the theorems

| Statement | End-to-end declaration | Form with the classical solution and flow supplied |
| --- | --- | --- |
| Square-root logarithmic window | [`EndToEnd.thm_simple`](TerminalFieldCoulomb/EndToEnd.lean) | [`thm_simple`](TerminalFieldCoulomb/Frozen/ThmSimple.lean) |
| Polynomial diffusion $N^{-\delta}$ for $0\lt\delta\lt 2/3$ | [`EndToEnd.cor_frozen_a`](TerminalFieldCoulomb/EndToEnd.lean) | [`cor_frozen_a`](TerminalFieldCoulomb/Frozen/CorFrozenA.lean) |
| Near-critical diffusion $N^{-2/3}\exp(L_N)$ above the square-root window | [`EndToEnd.cor_frozen_b`](TerminalFieldCoulomb/EndToEnd.lean) | [`cor_frozen_b`](TerminalFieldCoulomb/Frozen/CorFrozenB.lean) |
| Cube-root logarithmic window, with the same conclusions and rate | [`EndToEnd.thm_cube`](TerminalFieldCoulomb/EndToEnd.lean) | [`thm_cube`](TerminalFieldCoulomb/Frozen/ThmCube.lean) |

The declaration names in the table are relative to `TerminalFieldCoulomb`. See [statement details and scope](docs/STATEMENTS.md), [verification](docs/VERIFICATION.md), and [third-party provenance and licenses](THIRD-PARTY.md).

## Build and inspect

Use Elan with the pinned Lean **v4.34.1** toolchain. Lake uses Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and all transitive dependency revisions in `lake-manifest.json`. Do not update the manifest if reproducing the checked build.

```bash
lake exe cache get
lake build
lake env lean verification/PublicImport.lean
lake env lean verification/ExactTypeChecks.lean
lake env lean verification/DefinitionChecks.lean
```

The first line obtains Mathlib's cache if reachable. To compile every project and vendored Lean module explicitly, run `xargs lake build < verification/modules.txt` in the project root. No private Lean paths or separately installed project libraries are needed.

## Errata and deviations

See [the source-by-source record](docs/ERRATA-AND-DEVIATIONS.md). No mathematical erratum is asserted. The record distinguishes conventions and proof changes from errors in published mathematics.

The vendored HRS and Tau Ceti modules carry their own Apache-2.0 licenses. No separate license is declared for the original Lean code. The source manuscript is not part of this release.

