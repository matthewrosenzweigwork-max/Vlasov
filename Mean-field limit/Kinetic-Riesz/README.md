# On the propagation of chaos for kinetic Riesz systems

**Matthew Rosenzweig** · [Manuscript (PDF)](Manuscript/kinetic-riesz.pdf) · [Hexagon 2612.02022v1](https://hexagonmath.org/2612.02022v1) · [Lean proofs and build instructions](Lean/)

Can a Vlasov solution predict the motion of a few particles when the initial particle law looks independent? For repulsive Coulomb interactions in dimensions three and four, the answer depends on *how* it looks independent. Two sequences can have exactly the same one-particle marginal, vanishing relative entropy for every fixed marginal, and the same limiting energy, yet give different predictions at time one.

**The contrast (Theorem 1.1).** Both sequences start from the same smooth, compactly supported one-particle density. For the first sequence, any fixed number of particle paths converge in law on every finite time interval to independent Vlasov characteristics. For the second, a smooth position observable taking values in $[0,1]$ has limiting upper expectation at most $1/2$ along even particle numbers, although the Vlasov prediction at time one is $1$. Mixing the two sequences in equal proportions gives a two-particle covariance with lower limit at least $1/16$ along even particle numbers. [Lean statement](Lean/KineticRiesz/Frozen/LaneG/ThContrast.lean) · [Proof](Lean/KineticRiesz/Impl/LaneG/ThContrast.lean)

**When chaos propagates (Theorem 1.2).** Assume a force smooth to order two away from the origin with the paper’s [Riesz-type bounds](Lean/KineticRiesz/Frozen/Shared/KernelBounds.lean), and an initial density satisfying its weighted [length condition](Lean/KineticRiesz/Frozen/Shared/IsLengthAdmissible.lean). Let the particle laws be [contiguous](Lean/KineticRiesz/Frozen/Shared/ContiguousTo.lean) to the product: events whose product probability tends to zero must also have particle probability tending to zero. For $s\geq 0$, the [range](Lean/KineticRiesz/Frozen/Shared/EqRange.lean) is

| Dimension | Force exponent |
|---|---|
| $d=2$ | $s\lt 5-\sqrt{22}$ |
| $d=3$ | $s\leq 0.902$ |
| $d=4$ | $s\leq 1.455$ |
| $d\geq5$ | $s\lt(d-1)/2$ |

Before the maximal existence time of the Vlasov solution, the probability of particle breakdown tends to zero. The mean over particles of their largest path discrepancy on $[0,T]$ tends to zero in probability. Contiguity persists at any times $t_N\in[0,T]$; with symmetric initial laws the $k_N$-particle marginals converge in total variation to the product, uniformly on $[0,T]$, for $1\leq k_N=o(N)$. Both $1/N$ and $1/(N-1)$ normalizations are covered. [Lean statement](Lean/KineticRiesz/Frozen/LaneC/ThmMain.lean) · [Proof](Lean/KineticRiesz/Impl/LaneC/ThmMain.lean)

**Where correlations cause failure (Theorem 1.6).** For $0\lt s\lt d$, or the logarithmic case $s=0$ in $d\geq2$, symmetric correlated initial laws can satisfy the same marginal and energy conditions while giving the wrong one-particle prediction at time one. The test again separates $1$ from at most $1/2$ along a subsequence: even sizes in $d\geq2$, multiples of three in $d=1$. The theorem also quantifies the relative entropy of the full particle law. [Lean statement](Lean/KineticRiesz/Frozen/LaneG/ThFailure.lean) · [Proof](Lean/KineticRiesz/Impl/LaneG/ThFailure.lean)

**Scope.** The counterexamples use correlated laws, not independent samples. In particular, none of these theorems decides the genuinely i.i.d. three-dimensional Coulomb problem ($s=1$). The [30-result correspondence](Lean/docs/STATEMENT_MAPPING.md) covers all numbered manuscript statements, but some supporting results are narrower than a literal reading. For example, Lemma 2.2 allows the constant to depend on dimension, and Lemma 5.1 gives its perturbation bound for sufficiently large particle numbers.

## Reading the formalization

- [Three exact Lean statements](Lean/docs/HEADLINE-STATEMENTS.md) · [How the proofs fit together](Lean/docs/PROOF-GUIDE.md) · [All 30 paper results and their declarations](Lean/docs/STATEMENT_MAPPING.md)
- [Build and run the public checks](Lean/) · [What each check establishes](Lean/docs/VERIFICATION.md). Lean checks proofs of Lean statements. The statement-to-paper correspondence is a separate review. The original 59 Comparator comparisons were private; the public build does not rerun them.

The revised source was built from a clean checkout on December 21, 2026. All 3,521 project modules passed a fresh Lean kernel replay, including the smooth-truncation construction used in the tagged-particle theorem. The separate check that all four premises hold together also passed.

## Errata and deviations

For [Hexagon 2612.02022v1](https://hexagonmath.org/2612.02022v1), the [independently reviewed record](Lean/docs/ERRATA-AND-DEVIATIONS.md) reports **0 errata and 45 deviations**. It separates conventions, strengthenings, narrower claims, and proofs supplied in place of citations. No narrowing of a main theorem was identified. There was no line-by-line verification of the manuscript’s prose proofs.

## Citation, credits and license

Matthew Rosenzweig, *On the propagation of chaos for kinetic Riesz systems*, [Hexagon 2612.02022v1](https://hexagonmath.org/2612.02022v1) (2026). [Citation metadata](CITATION.cff) · [Formalization metadata](formalization.yaml).

Rosenzweig directed the project. The manuscript records OpenAI ChatGPT Astra-6.3 as its principal AI tool. Claude Opus, Sonnet and Haiku 5.5 coordinated the formalization, wrote and reviewed statements and proofs, and ran checks. Other AI sessions contributed proofs; their model identities are not established. See [credits and provenance](Lean/docs/CREDITS.md).

No separate license is declared for the original Lean code. The [third-party notices](Lean/THIRD-PARTY.md) identify the ported files and the Mathlib-derived material to which Apache-2.0 applies.
