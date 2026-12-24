# Kinetic Riesz: Palomar verification

This candidate copies the verified Lean code from [the published Vlasov release](https://github.com/matthewrosenzweigwork-max/Vlasov/tree/7d282e94a3e264c97d28530794416c5dd53e1373/Mean-field%20limit/Kinetic-Riesz). It does not change that release or the manuscript. The Lean code in this repository is licensed under [Apache-2.0](LICENSE), with the original notices preserved. The manuscript is not redistributed here and its license is unchanged. This repository is prepared for Palomar verification; no new Comparator pass or registry registration is claimed.

## Source and checks

- Pin: `7d282e94a3e264c97d28530794416c5dd53e1373` (Lean 4.35.0).
- [Source paper](https://hexagonmath.org/2612.02022v1).
- [Statement correspondence](https://github.com/matthewrosenzweigwork-max/Vlasov/tree/7d282e94a3e264c97d28530794416c5dd53e1373/Mean-field%20limit/Kinetic-Riesz/Lean/docs/STATEMENT_MAPPING.md) and [deviations](https://github.com/matthewrosenzweigwork-max/Vlasov/tree/7d282e94a3e264c97d28530794416c5dd53e1373/Mean-field%20limit/Kinetic-Riesz/Lean/docs/ERRATA-AND-DEVIATIONS.md).
- [Original verification](https://github.com/matthewrosenzweigwork-max/Vlasov/tree/7d282e94a3e264c97d28530794416c5dd53e1373/Mean-field%20limit/Kinetic-Riesz/Lean/docs/VERIFICATION.md) and [credits](https://github.com/matthewrosenzweigwork-max/Vlasov/tree/7d282e94a3e264c97d28530794416c5dd53e1373/Mean-field%20limit/Kinetic-Riesz/Lean/docs/CREDITS.md).

The original Challenges are assembled from the released frozen definitions and statement heads with deliberate holes for the selected proofs. Configuration 16 is a separate pilot for the principal propagation theorem, with independently copied statement definitions in namespace `PalomarKineticRiesz`, and a Solution that imports and transports the original proved theorem. There are 59 manuscript-mapped theorem declarations and one additional smooth-truncation witness. Any repeated support declaration is explicitly included in the comparison. Independent statement review of the original frozen heads is distinct from the new challenge packaging.

## Configurations

| Config | Mathematical statements | Targets | Challenge lines |
| --- | --- | ---: | ---: |
| [comparator-01.json](comparator-01.json) | Theorem 3.1 · `thm:fluct` | 7 | 954 |
| [comparator-02.json](comparator-02.json) | Proposition 6.5 · `pr:gibbs`; Theorem 1.6 · `th:failure` | 5 | 957 |
| [comparator-03.json](comparator-03.json) | Corollary 4.8 · `cor:equal`; Proposition 4.6 · `pr:continuum` | 2 | 915 |
| [comparator-04.json](comparator-04.json) | Proposition 6.5 · `pr:gibbs`; Theorem 1.8 · `th:slow` | 7 | 946 |
| [comparator-05.json](comparator-05.json) | Lemma 6.3 · `lem:gavg`; Lemma 6.2 · `lem:packet`; Lemma B.1 · `lem:local` | 5 | 937 |
| [comparator-06.json](comparator-06.json) | Corollary 1.7 · `cor:cov`; Theorem 1.1 · `th:contrast`; Lemma 2.2 · `lem:stats` | 3 | 931 |
| [comparator-07.json](comparator-07.json) | Proposition 4.5 · `pr:many`; Theorem 4.1 · `th:class`; Lemma 4.2 · `lem:powers` | 3 | 934 |
| [comparator-08.json](comparator-08.json) | Theorem 1.5 · `th:main`; Lemma 4.4 · `lem:restore` | 5 | 885 |
| [comparator-09.json](comparator-09.json) | Proposition 2.7 · `prop:gradient`; Lemma 2.6 · `lem:fieldder` | 2 | 889 |
| [comparator-10.json](comparator-10.json) | Lemma 4.3 · `lem:est`; Lemma 2.1 · `lem:mom` | 4 | 819 |
| [comparator-11.json](comparator-11.json) | Theorem 3.3 · `thm:tagged`; Proposition 2.3 · `prop:criterion`; Theorem 1.2 · `thm:main` | 9 | 936 |
| [comparator-12.json](comparator-12.json) | Theorem 6.1 · `th:round`; Corollary 1.3 · `cor:global` | 3 | 954 |
| [comparator-13.json](comparator-13.json) | Lemma 2.5 · `lem:pair` | 1 | 660 |
| [comparator-14.json](comparator-14.json) | Corollary 2.8 · `cor:contig`; Corollary 1.4 · `cor:weak` | 4 | 692 |
| [comparator-15.json](comparator-15.json) | Lemma 5.1 · `lem:perturb` (independent copied statement, proof transport) | 1 | 451 |
| [comparator-16.json](comparator-16.json) | Theorem 1.2 · `thm:main` (principal statement only) | 1 | 389 |

The matching metadata is `registrations/NN/formalization.yaml`. Each configuration is intended for a separate Palomar entry; the proof tree is not duplicated. All 15 Challenge modules elaborated successfully with Lean 4.35.0 on December 23, 2026 (the named theorem holes are intentional). This does not verify the Solutions or constitute a new Comparator result. The initial official configuration 11 preflight rejected a strict syntactic discrepancy caused by generated nested-proof names in the flattened Challenge; it is not a successful comparison.

Configuration 16 keeps both the original proof tree and all 15 earlier configurations. Its exact statement and definition closure passed a local invocation of the pinned Comparison routine against a proof-free diagnostic of the original statement. The diagnostic deliberately had a proof hole and does not certify any proof. It is not part of this repository. The proof-bearing Solution imports the original theorem and supplies a transport through definitional equalities and a direct equivalence of the two characteristic-solution structures. The official preflight must verify the actual proof-bearing Solution. No other declarations are claimed verified by configuration 16.

## Build and verification

Use the pinned toolchain and unchanged `lake-manifest.json`; obtain Mathlib cache, then `lake build`. Run each challenge separately and compare with its matching configuration using the official pinned Comparator and independent kernels. The original release includes additional diagnostics documented at its verification link above; the diagnostic files in this copy have only a required module header added for registry intake.

Configuration 15 now uses the independently copied statements in `PalomarKR15`. Its Solution imports the unchanged original `KineticRiesz.LaneG.lem_perturb` and transports its proof to the equivalent copied proposition. The prior flattened Challenge comparison rejected a constant-identity discrepancy at `IsGroupOrbit`, not a mathematical proof; fresh full verification is required for this revision.

Configuration 13 now uses independent copied definitions in `PalomarKR13`; the Solution transports the original released theorem(s) to the copied statements. A fresh official proof-bearing verification is required.

Configuration 01 uses independently copied statements in `PalomarKR01` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 09 uses independently copied statements in `PalomarKR09` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 14 uses independently copied statements in `PalomarKR14` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 03 uses independently copied statements in `PalomarKR03` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 07 uses independently copied statements in `PalomarKR07` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 08 uses independently copied statements in `PalomarKR08` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 10 uses independently copied statements in `PalomarKR10` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 02 uses independently copied statements in `PalomarKR02` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 04 uses independently copied statements in `PalomarKR04` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 05 uses independently copied statements in `PalomarKR05` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 06 uses independently copied statements in `PalomarKR06` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 11 uses independently copied statements in `PalomarKR11` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.

Configuration 12 uses independently copied statements in `PalomarKR12` with proof transport from the released mathematical results. Fresh proof-bearing verification is required.
