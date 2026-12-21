# Errata and deviations

> **Independently reviewed.** Every entry of this record was checked, entry by entry, against the TeX file recorded in [SOURCE-VERSION.md](SOURCE-VERSION.md) and against the Lean declarations of this release, by reviewers who did not write the record. Their corrections are applied, and the corrected record was rechecked. The review compared statements and named declarations; it did not re-check Lean proofs (the kernel and the axiom audit do that) and did not elaborate any Lean code. Items that remain open are marked in the text: the route-verdict confirmation in "How the formal proofs differ", and the points stated as not verified or not traced.

This record lists the deliberate differences between the Lean statements and the manuscript, grouped by kind, and summarizes how the Lean proofs differ from the manuscript's proofs. Smaller per-statement encoding details are recorded in the notes of [STATEMENT_MAPPING.md](STATEMENT_MAPPING.md).

**Errata versus deviations.**
- An **erratum** is a defect in the manuscript itself.
- A **deviation** is a deliberate difference that is not a defect. Examples are a convention forced by Lean, the reading chosen for ambiguous wording, a strengthened or reformulated statement, a supplied argument, and a different proof route.

**Policy on gaps.** A gap counts as an erratum only when a printed assertion is false. Where the printed argument leaves a true step unwritten and the Lean proof supplies it, the item is listed as a deviation.

**No erratum is asserted.** Relative to the readings recorded in this record, each deviation below either leaves the meaning of a numbered statement unchanged or strengthens it, with the exceptions listed here. The first eight of the nine exceptions are narrower than a literal reading of the printed text, or, for `lem:local`, than a recorded alternative reading; none affects a main theorem. The first bullet also names a standing range, the premise $3 \le d \le 5$ of that part of Section 2 (C13), which is listed for visibility and is not a narrowing. The last bullet concerns a helper declaration that is conditional on its own, while its row is covered by an unconditional form. All nine are recorded as notes on the existing entries named in parentheses, not as new entries, so the count of deviations is unchanged.
- `lem:fieldder`: the position-shift case is admitted only in the third distance range, narrower than a literal reading of "any" hit (`KineticRiesz/Frozen/LaneC/Sec2/LemFieldderV2.lean:101`). This follows the manuscript's own introduction of the shifted positions for the third range. The lemma, like `prop:gradient`, also carries the standing premise $3 \le d \le 5$ of Section 2 (`LemFieldderV2.lean:69`, `KineticRiesz/Frozen/LaneC/Sec2/PropGradient.lean:63`) (S15, C13).
- `lem:fieldder` and `prop:gradient`: the constants are chosen after the cutoff radius and the parameters $h_0$, $\delta$ and $\kappa$, which the printed constant convention of Section 2 does not all list (C14).
- `lem:stats`: the constant the manuscript calls absolute is chosen after the dimension (`KineticRiesz/Frozen/LaneB/LemStats.lean:50`, constants at l.63 and l.72), so it may depend on $d$. The statement is generic in $d$ (C14).
- `pr:many`: the statement assumes $0 \lt T$ (`KineticRiesz/Frozen/LaneF/PrMany.lean:82`), so the degenerate case $T = 0$ is not asserted. The statement is made on intervals of smooth existence of positive length (S7).
- `cor:contig`: the equivalence at time $t$ is stated for $t \ge 0$ only (`KineticRiesz/Frozen/LaneC/CorContig.lean:82`), because path laws are defined on $[0, T]$. Negative times follow by reversing velocities, an argument that is not formalized (S12).
- `lem:perturb`: the bounds are asserted for all sufficiently large $N$ (`KineticRiesz/Frozen/LaneG/LemPerturb.lean:62`, `:96`); the printed lemma has no size restriction, but it is used only in the manuscript's asymptotic setting. For triples on the line, the "sufficiently small neighborhood" of the reference triple is an existential neighbourhood chosen before the other parameters (`LemPerturb.lean:89`) (S10).
- `lem:est`: the bounds are asserted for all sufficiently large $N$ (`KineticRiesz/Frozen/LaneF/LemEst.lean:93`), where the printed lemma has no size restriction; this is the manuscript's asymptotic setting (C9, S7).
- `lem:local`: "divergence" in the continuation criterion is read as unboundedness, the usual reading (`KineticRiesz/Frozen/LaneA/LemLocal.lean:80–89`). Under the reading "tends to infinity", the Lean clause is weaker (S3).
- `lem:gavg`: the declaration `lem_gavg_v3` on its own is conditional on the conclusions of `lem:packet` other than the variance clauses. Those hypotheses are discharged in the proof of the unconditional literal form, which the row also ships (S16).

**Source and locations.**
- **Source:** Hexagon 2612.02022v1. The exact TeX file used for the comparison is recorded in [SOURCE-VERSION.md](SOURCE-VERSION.md). This record concerns only differences between the Lean statements and that source.
- **Locations** are given by the manuscript's LaTeX labels for statements and equations, and by section or appendix names. Printed theorem numbers are not used, because this record has not been checked against a typeset copy.
- **Counting:** one entry per deliberate choice. A grouped entry may cover the same convention in several statements.

**Main theorems.** The main results are `thm:main`, `th:main`, `th:contrast` and `th:failure`, with their Lean declarations listed in [STATEMENT_MAPPING.md](STATEMENT_MAPPING.md). No erratum affects them. Their shipped declarations depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, according to the axiom audit in a private run on a fresh checkout of this exact tree (see [VERIFICATION.md](VERIFICATION.md)).

## Counts

| Source | Errata | Deviations |
|---|---|---|
| The manuscript | 0 | 45 |
| Cited preprints (used only for definitions; see the end of this record) | 0 | 0 |
| **Total** | **0** | **45** |

The nine exceptions listed at the top of this record (eight narrowings, the first of which also names a standing range, and the conditional form of `lem_gavg_v3`) are notes on existing entries, not separate entries; they do not change these counts.

Of the 45 deviations:
- 14 are conventions that apply throughout (C1–C14);
- 19 are choices specific to one statement (S1–S19);
- 12 are supplied arguments or replaced citations (P1–P12).

## The manuscript

### Errata

None.

During the formalization, reviewers looked at these candidate findings and did not confirm any of them as an erratum:
- a missing nonnegativity condition on a bound in `lem:stats`. The source's own norm bound implies it, so it is only a typing artifact; see S4.
- an equality in the joint-entropy argument. It is the exact chain rule against a product reference, so it is correct.
- a separation condition that would fail for unconditioned i.i.d. centers. The manuscript conditions on separation, so there is no problem.

### Deviations

#### Summary

| # | Location | Kind | Lean statement affected |
|---|---|---|---|
| C1 | positions, phase space and norms (throughout) | convention | all |
| C2 | Riesz kernel and potential at the origin | convention (total functions) | all with a kernel or potential |
| C3 | relative entropy and integral-defined quantities | convention | all with entropy or energy |
| C4 | total variation distance | convention | `thm:main`, `cor:global`, `cor:weak`, `prop:criterion`, `th:main`, `th:class`, `pr:many`, `pr:continuum` |
| C5 | particle paths after breakdown | convention and strengthening | all law statements through paths |
| C6 | existence times of the limit equation | convention | all with existence times |
| C7 | "the" solution and flow | strengthening | all that refer to the limit solution |
| C8 | `eq:energy` | strengthening (conclusions only) | all with the energy condition |
| C9 | "sufficiently small / close / large" | reformulation | `lem:mom`, `lem:local`, `lem:pair`, `lem:fieldder`, `prop:gradient`, `lem:est`, `lem:perturb`, `th:round`, `th:slow`, `pr:gibbs` |
| C10 | limsup and liminf bounds | equivalent reformulation | `th:failure`, `th:contrast`, `cor:cov`, `th:slow`, `th:round`, `pr:gibbs` |
| C11 | marginals of growing size | reformulation | `thm:main`, `cor:global`, `cor:weak`, `prop:criterion`, `th:class` |
| C12 | references to constructions made in the text | interpretation or strengthening | `th:class`, `lem:est`, `pr:many`, `cor:equal`, `lem:gavg` |
| C13 | standing assumptions | convention | all |
| C14 | order and dependence of constants | interpretation; narrower for `lem:stats` | `lem:mom`, `lem:stats`, `lem:pair`, `lem:fieldder`, `prop:gradient` |
| S1 | `thm:main` | split | `thm:main` |
| S2 | `cor:weak` | split; reading | `cor:weak` |
| S3 | `lem:local` | readings (one narrower); strengthening | `lem:local` |
| S4 | `lem:stats` | strengthening; typing | `lem:stats` |
| S5 | `prop:criterion` | strengthening | `prop:criterion` |
| S6 | `th:main` | strengthening | `th:main`, `cor:equal` (`th:main` part) |
| S7 | `th:class`, `lem:est`, `cor:equal`, `pr:many` | reading of the time range (narrower for `pr:many`: $0 \lt T$; for `lem:est`: large $N$) | these four |
| S8 | `cor:cov` | reading | `cor:cov` |
| S9 | `th:failure` | reading | `th:failure`, `pr:gibbs` (`pr_gibbs_failure`) |
| S10 | `lem:perturb` | strengthening; readings (narrower for every N) | `lem:perturb` |
| S11 | `th:round` | reading; convention | `th:round`, `pr:gibbs` (`pr_gibbs_round`) |
| S12 | `cor:contig` | encoding (narrower: t ≥ 0); reading | `cor:contig` |
| S13 | `thm:fluct` | scope; transcribed definitions | `thm:fluct`, `thm:tagged` |
| S14 | `thm:tagged` | strengthening; equivalent conventions | `thm:tagged` |
| S15 | `lem:fieldder` | reading (narrower); standing range | `lem:fieldder` |
| S16 | `lem:gavg` | reading; conditional and literal forms | `lem:gavg` |
| S17 | `pr:continuum` | reading | `pr:continuum`; the `eq:slabs` reading also `th:main`, `cor:equal` |
| S18 | `th:slow` | split; reading | `th:slow` |
| S19 | `pr:gibbs` | split; order of quantifiers | `pr:gibbs` |
| P1 | Appendix A, perturbed exponents | supplied argument | proofs only |
| P2 | `cor:cov`, a borderline case | supplied argument | proofs only |
| P3 | proof of `thm:tagged`, pair estimate without the score | supplied argument | proofs only |
| P4 | `th:round`, odd particle numbers | supplied argument | proofs only |
| P5 | `eq:energy` for i.i.d. data | supplied bridge to the manuscript's Section 4 argument | proofs only |
| P6 | Section 5 failure construction | supplied argument; generalization | proofs only |
| P7 | Appendix B, weighted class and `cor:weak` | supplied argument | proofs only |
| P8 | short bridges in Section 5 | supplied argument | proofs only |
| P9 | cited compensated-integrability inequality | proved in Lean instead of cited | proofs only |
| P10 | cited partition-function bound | replaced by a self-contained argument | proofs only |
| P11 | short bridges in the `th:slow` and `lem:gavg` arguments | supplied argument | proofs only |
| P12 | `lem:packet`, steps asserted in the text | supplied argument | proofs only |

#### Conventions (C)

1. **Positions, phase space and norms.**
   - Positions are points of Euclidean space. Phase space is the product of position and velocity space, with Lean's product norm, which is the maximum of the two Euclidean norms.
   - This norm appears only where the conclusion does not change under an equivalent norm, or inside an existential constant.
   - Where a fixed radius matters, as for the phase cutoff in `thm:tagged`, the Euclidean phase norm is written out explicitly.
   - **Effect:** none on the meaning of any statement.

2. **Riesz kernel and potential at the origin.**
   - In Lean the kernel and potential are total functions, so they have some value at the origin, where the manuscript leaves them undefined.
   - Every use either evaluates them away from collisions or integrates them against laws that have densities, so that value never matters.
   - The rows stated for a general kernel $K$ (`thm:main`, `cor:weak`, `prop:criterion`, `lem:pair`, `lem:fieldder`, `prop:gradient`, `thm:fluct`, `thm:tagged`, and the helpers `linBackward_existsUnique` and `kernel_locallyIntegrable`) likewise leave $K(0)$ arbitrary; they hold for every value.
   - **Effect:** none.

3. **Relative entropy and integral-defined quantities.**
   - Relative entropy is the Kullback–Leibler divergence with values in $[0,\infty]$.
   - Where the manuscript makes the finiteness of an integral part of a condition, the integral is a lower integral of a nonnegative quantity, or the condition carries explicit integrability clauses.
   - **Effect:** a Lean default value (for example, zero for a non-integrable function) cannot make a clause hold trivially.

4. **Total variation.**
   - The total variation distance is the unhalved $L^1$ distance, with values in $[0,\infty]$.
   - This is the manuscript's own normalization: it defines the total variation norm as a supremum over test functions bounded by one. Every total-variation conclusion in the manuscript is, in any case, a limit equal to zero.
   - **Effect:** none.

5. **Particle paths after breakdown.**
   - The particle path is the unique collision-free solution when one exists, and the zero path otherwise. This is the manuscript's own convention.
   - A law pushed forward by a non-measurable map would be zero, which could make a conclusion empty. So every conclusion about the law of paths also asserts measurability of the path map under the law in question.
   - **Effect:** the conclusions gain measurability conjuncts, which strengthens them.

6. **Existence times of the limit equation.**
   - The existence time of the weighted class (`vlasovTStar`, $T_*$), the maximal time of the rotation class (`rieszTMax`, $T_{\max}$) and the forward and backward smooth lifespans are defined literally as suprema in $[0,\infty]$.
   - `pr:continuum` characterizes $T_{\max}$, and `lem:local` characterizes the smooth lifespans.
   - For $T_*$ the release contains only partial results: `cor:weak` gives $T \lt T_*$ from a weak solution, and `cor:global` gives $T_* = \infty$ in its cases. No general positivity theorem for $T_*$ is included. The docstring of `vlasovTStar` names a declaration `vlasovTStar_spec`, which does not exist in this release; see the README note on comments in the Lean files.
   - **Effect:** none on statement content. The premise $0 \lt T \lt T_*$ of `thm:main` is the manuscript's own.

7. **"The" solution and flow.**
   - Where a statement refers to "the" solution or characteristic flow on a time interval, the Lean statement asserts that a solution and flow exist in the stated class, that they are unique on that interval, and that the conclusions hold for them.
   - The Section 2 lemmas `lem:pair`, `lem:fieldder` and `prop:gradient`, and the helper `linBackward_existsUnique`, instead take an arbitrary solution in the class as a hypothesis. This is at least as strong whenever the solution exists.
   - **Effect:** the conclusions gain existence and uniqueness, which strengthens them.

8. **The energy condition `eq:energy`.**
   - The Lean predicate also requires finiteness of each part of $H(f_0)$ (`VlasovEnergyFinite`) and that the initial laws give zero mass to collision configurations. `cor:equal` uses the same predicate along its size sequence (`EnergyAlong`).
   - It is used only in conclusions, where the constructed laws have densities and the extra clause is true.
   - **Effect:** a strengthening of the conclusions.

9. **"Sufficiently small", "sufficiently close" and "large enough".**
   - These are encoded as "there is a threshold such that, for every choice beyond it", in the order in which the manuscript makes the choices.
   - `lem:est` and `lem:perturb` assert their bounds for all sufficiently large $N$, although their printed statements do not say so; their constructions are made only for large $N$. For both lemmas this is listed among the exceptions above (S7, S10).
   - **Effect:** equivalent, except as noted for `lem:est` and `lem:perturb`.

10. **Limsup and liminf bounds.**
    - "limsup of the absolute value is positive" is written as "there is δ > 0 such that the absolute value exceeds δ frequently".
    - "limsup is at most c" is written as "for every ε > 0, eventually at most c + ε".
    - "liminf is at least c" is written as "for every ε > 0, eventually at least c − ε".
    - These are the same along the stated subsequences.
    - **Effect:** equivalent.

11. **Marginals of growing size.**
    - For $1 \le k_N$ with $k_N/N \to 0$, the marginal of size $k_N$ is used once $k_N \le N$, which holds eventually.
    - `th:class` (for $q = 0$) also uses marginals of growing size, with the manuscript's condition $k = o(N/\log N)$ encoded as $k_N \log N / N \to 0$, by the same device.
    - **Effect:** equivalent.

12. **References to constructions made in the text.** Some statements refer to objects built elsewhere in the text, such as "the grids", "the procedure below" or "these choices". In those cases the Lean statement does one of two things:
    - It quantifies over every object that satisfies the conclusions of the lemma that produces it. The example is `lem:est`. The proof uses only those properties, and the manuscript's own construction satisfies them. `lem:gavg` has this form as well, with `lem:packet` as the producing lemma: `lem_gavg_v3` takes the conclusions of `lem:packet` other than the variance clauses as hypotheses. The unconditional literal form of `lem:gavg` is shipped as well (see S16).
    - It quantifies existentially over the construction, with every clause that ties the construction to its targets. Examples are `th:class` and `pr:many`. `cor:equal` instead fixes the grids to the cubes of side ⌈n^β⌉ used in its proof. Among the construction parameters, its `th:class` part is then existential only in θ; its `th:main` part is existential over the initial laws, as `th:main` is.

    A third form: constructions of Section 2 (the truncations, the field decomposition and the pair primitive) are transcribed as concrete definitions used by `lem:pair`, `lem:fieldder` and `prop:gradient`.

    **Effect:** the first form is a strengthening. The one exception is `lem_gavg_v3` on its own, which is conditional on `lem:packet`; its hypotheses are discharged by `lem_packet` in the proof of the literal form, which covers the `lem:gavg` row (see S16). The second form is the literal reading. In `cor:equal` the fixed grids are the proof's own choice of witness, so its `th:class` part is at least as strong as the existential form.

13. **Standing assumptions.**
    - Ranges that the manuscript fixes once for a section are explicit premises of each Lean statement. Examples are $0 \le s \lt d$, and $p = d - q \ge 2$ in Section 4.
    - A statement that restates its own range uses that range.
    - **Effect:** none.

14. **Order and dependence of constants.**
    - In `lem:stats` the "absolute" constant is chosen after the dimension variable (`KineticRiesz/Frozen/LaneB/LemStats.lean:50`, l.63 and l.72), so it may depend on $d$. Under the literal reading, a constant chosen before $d$, the Lean statement is narrower; this is listed among the exceptions above. In `lem:mom` the constant is chosen first, but the statement is universe-polymorphic, so there is one constant per universe level.
    - The convention for constants in Section 2 does not list the cutoff radius among their dependencies. But the proofs of `lem:fieldder` and `prop:gradient` use a far-field bound that depends on it. Those two statements therefore choose the constant after the cutoff radius, and also after the parameters $h_0$, $\delta$ and $\kappa$; $h_0$ is likewise not listed in the printed convention.
    - `lem:pair` chooses its constants before the cutoff parameters, as the convention says.
    - In the manuscript's proof of `thm:main`, the radius is fixed before these lemmas are applied. The shipped Lean proof of `thm_main` does not use `lem_fieldder_v2` or `prop_gradient`.
    - **Effect:** no main result is affected.

#### Statement-specific choices (S)

1. **`thm:main`: split.**
   - The theorem is stated for data satisfying the length condition `eq:length`.
   - A separate declaration shows that the simpler sufficient condition `eq:easy` implies the length condition.
   - Composing the two gives the "in particular" clause. The composed form is not a separate declaration in this release.

2. **`cor:weak`: split and readings.**
   - The corollary is three declarations whose conjunction is the corollary: the spatial-integrability case, the $L^2$ case, and the conclusions.
   - No $T \gt 0$ premise is added.
   - Equality with the smooth solution is stated existentially, not by quantifying over a solution class.
   - The conclusions part is guarded by $0 \lt T$: "all the conclusions" is read as the conclusions of `thm:main`, which that theorem states only for $0 \lt T \lt T_*$. The degenerate case $T = 0$ of those conclusions is not asserted.
   - "Distributional solution" and "force $K * \rho_g$" are encoded with the local integrability and measurability clauses that make them meaningful (see C3).

3. **`lem:local`: readings and strengthenings.**
   - "Any fixed finite interval containing zero" is read literally as two-sided.
   - Local existence is on a two-sided interval, and the continuation criterion covers both time directions. This is a strengthening, and the proof covers it by time reversal.
   - The coupling constant is a parameter of the lemma.
   - Dimension one is allowed for $s \gt 0$, as the manuscript says.
   - "Divergence" in the continuation criterion is read as unboundedness: the support radius or the $C^6$ norm of the force is unbounded on the existence interval, so its limsup is infinite. This is what the proof gives. The stronger reading "tends to infinity" is not claimed; under that reading the Lean clause is weaker (see the exceptions above).

4. **`lem:stats`: generality and typing.**
   - The lemma is stated for an arbitrary probability law, which is a strengthening.
   - In the tail bound, the bound on a norm carries a premise that it is nonnegative. This is forced by the encoding in extended reals, and the manuscript's norm bound implies it.
   - The tail bound also assumes that the limit kernel is almost everywhere strongly measurable, and "canonical" and "centered" include integrability of the kernel. Both are implied by the printed $L^2$ and centering hypotheses.
   - The constant the manuscript calls absolute is chosen after the dimension (C14).

5. **`prop:criterion`: weaker hypothesis.**
   - The criterion's parameter ranges over positive integers.
   - Lipschitz regularity is required only on the time interval.
   - Both make the hypothesis weaker and so the proposition stronger.

6. **`th:main`: joint construction.**
   - A single sequence of initial laws carries every clause: the convergence clauses, lower semicontinuity, the regularity transfers and the mixture structure.
   - The manuscript says such a sequence "may be chosen", so this is a strengthening.
   - The `th:main` part of `cor:equal` carries the same joint construction along its subsequence.

7. **`th:class`, `lem:est` and `cor:equal`: time range.**
   - The manuscript fixes $T \lt T_{\max}$ without requiring $T \gt 0$. `th:class`, `lem:est` and the `th:class` part of `cor:equal` add no positivity premise.
   - `th:main`, and the `th:main` part of `cor:equal`, keep $0 \lt T$, as printed.
   - `pr:many` is the exception in this section: it is stated for $0 \lt T$, with smooth existence on $[0,T]$ (`KineticRiesz/Frozen/LaneF/PrMany.lean:82`). Its degenerate case $T = 0$ is not asserted; this is listed among the exceptions above.
   - `lem:est` asserts its bounds only for all sufficiently large $N$ (`KineticRiesz/Frozen/LaneF/LemEst.lean:93`), where the printed lemma has no size restriction. This is listed among the exceptions above (C9).

8. **`cor:cov`: separate witnesses.**
   - Each of the two refinements chooses its own witnesses, following the separate sentences of the manuscript.
   - The standing condition $s \lt d - 1$ is not a premise, because each case implies it.

9. **`th:failure`: joint witnesses.**
   - The invariance clause, the entropy-rate clause and the logarithmic-case bounds are asserted for the same initial datum, test function and laws.
   - The `th:failure` part of `pr:gibbs` (`pr_gibbs_failure`) uses the same joint witnesses (see S19).

10. **`lem:perturb`: generality.**
    - The coupling $\lambda \gt 0$, the exponents $D$ and $H$ (within the printed constraints), the ball radii, the other allowed-set parameters and the compact parameter sets are universally quantified, where the manuscript fixes them.
    - Existence and uniqueness of the exact trajectory on $[-h,h]$ are added as conclusions.
    - The bounds are asserted for all sufficiently large $N$, beyond a threshold $N_0$ depending on the parameters (`KineticRiesz/Frozen/LaneG/LemPerturb.lean:62`, `:96`). This is the manuscript's asymptotic setting; under a literal "every $N$" reading the Lean statement is narrower.
    - For triples on the line, the "sufficiently small neighborhood" of the reference triple is an existential neighbourhood chosen before the other parameters (`LemPerturb.lean:89`).

11. **`th:round`: witnesses and conventions.**
    - The manuscript keeps the datum and test function of `th:failure`. The Lean statement instead takes its own witnesses and restates every property that the theorem uses, so nothing asserted by `th:round` is lost. The Lean statement does not assert that the same datum also satisfies the conclusions of `th:failure`.
    - "Along the even sizes" applies only to the gap clause.
    - Rounding uses a fixed sign at zero, which matters only on a null set.
    - `pr_gibbs_round` repeats the body of `th_round` and inherits these choices.

12. **`cor:contig`: encoding.**
    - "Any fixed time" is encoded as every $t \ge 0$ (`KineticRiesz/Frozen/LaneC/CorContig.lean:82`). The Lean statement covers $t \ge 0$ only; negative times follow by reversing velocities, an argument that is not formalized. This is listed among the exceptions above.
    - The chaos predicate leaves out the symmetry requirement of the manuscript's definition. The time-$t$ laws of both families are symmetric, so the equivalence is unchanged.

13. **`thm:fluct`: scope and external definitions.**
    - The headline statements use the 1/(N−1) normalization of the numbered statements. The remark on the 1/N normalization is outside them and is not formalized.
    - The definitions used in the duality clause of `thm:fluct` (not `thm:tagged`) are transcribed from two cited preprints; see the end of this record. The fidelity of the transcription to the preprints was not checked by the independent review.

14. **`thm:tagged`: admissible objects.**
    - The class of admissible truncation families is not restricted to "by convolution", which is a strengthening the proof supports.
    - The scale parameter is $\lambda = 2^{-n}$ with $n$ a natural number. Only the limit of small $\lambda$ matters, so this is equivalent to the manuscript's dyadic $\lambda \le r_0$.
    - The phase cutoff uses Euclidean radii.
    - Existence lemmas show that the universally quantified clause is not vacuous. Three are in the library; the fourth, for smooth truncation families, is in `supplementary/nonvacuity/`, outside the library build. See STATEMENT_MAPPING.md.

15. **`lem:fieldder`: scope of one hypothesis.**
    - The position-shift case of the interaction hypothesis is allowed only in the third distance range (`KineticRiesz/Frozen/LaneC/Sec2/LemFieldderV2.lean:101`). This follows the manuscript, which introduces the shifted positions "for the third" range, and its own uses of the lemma. It is narrower than a literal reading of "any" hit. The velocity-shifted case is admitted in both ranges, which is stronger.
    - Following Section 2, the lemma is stated for $3 \le d \le 5$, the dimensions in which the displacements are used (`LemFieldderV2.lean:69`). This is a standing range (C13); `prop:gradient` has the same premise.
    - The conclusion holds unconditionally, whereas the manuscript works on a good event.

16. **`lem:gavg`: unspecified constant, readings, and the conditional and literal forms.**
    - A constant that the manuscript leaves unspecified ("sufficiently large") is existentially quantified. It appears only in the counting condition. It is a bare existential, not the "every sufficiently large" form of C9; only its existence is used.
    - Other recorded readings: the unique-solution clause holds almost surely under the averaging law; in the upper bound the support condition is imposed at time −h, and at h under reflection; the supremum over the random density is read almost surely; the compact set $K$ depends only on η (stronger); "the supports at each stage" is checked for the two endpoint densities at ±h; and the parameter A ranges over all A ≥ A₀ for some A₀ > 1.
    - The conclusions also assert that the averaging law is a probability measure, measurability, and finiteness of the Vlasov energy.
    - Three declarations ship. `lem_gavg_literal_v3` is the form that matches the manuscript: its only hypotheses are $2 \le d$ and $0 \lt s \lt d$, and it asserts a packet with all the conclusions of `lem:packet` together with the conclusions of `lem:gavg` for every admissible choice of $c$, $p$ and $D$.
    - `lem_gavg_literal_of_forall_v3` has the identical statement. `lem_gavg_literal_v3` is proved directly from it, so there is a single proof. That proof obtains the packet from `lem_packet` and applies `lem_gavg_v3`, the general form, which takes the conclusions of `lem:packet` other than the variance clauses as hypotheses. On its own `lem_gavg_v3` does not assert that a packet exists; its hypotheses are discharged by `lem_packet` in this proof.

17. **`pr:continuum`: inequality between densities.**
    - "At most the initial density" is read almost everywhere, which is the only meaningful reading for densities.
    - The condition `eq:slabs` is imposed on the invariant lower semicontinuous representative of $f_0$ (as in the other rows that use the rotation-admissibility predicate directly, `th:main` and `cor:equal`). Reading `eq:slabs` as a condition on some representative of $f_0$, this is equivalent to the printed condition for both sums. This equivalence was checked by an independent reviewer as a hand argument, not in Lean: for the sup sum, lower semicontinuity bounds the representative on each slab by the essential supremum on a neighbourhood meeting boundedly many slabs; for the Lipschitz sum, finite slab Lipschitz constants make $f_0$ continuous, hence itself an invariant lower semicontinuous representative.

18. **`th:slow`: split into three declarations.**
    - `th_slow` states the main claim. `th_slow_part1` and `th_slow_part2` state the two cases of "More precisely".
    - Part 1 assumes that s is in the range of `eq:range`, or that $d \ge 3$ and s is in the range of `eq:life`. Part 2 assumes the negation of that condition, which is the manuscript's "remaining cases". The two premises are complementary, so the parts cover every case, and each premise can be satisfied.
    - Part 2's conclusion is the manuscript's two alternatives, written as a disjunction. "The example is a product law" is read as: the initial laws are the N-fold products of $f_0$, as in the proof.
    - **Effect:** the conjunction of the three declarations is the theorem.

19. **`pr:gibbs`: eight declarations, and the order of quantifiers in the budget clause.**
    - The proposition is stated once for each theorem it modifies: `pr_gibbs_round` for `th:round`, `pr_gibbs_failure` for `th:failure`, and `pr_gibbs_slow`, `pr_gibbs_slow_part1` and `pr_gibbs_slow_part2` for the three declarations of `th:slow` (S18). Each adds the modulated Gibbs clause `eq:gibbs`, for every B, to the parent's conclusions, for the same initial laws. `pr_gibbs_round` also adds the observed Gibbs clause, uniformly in β.
    - The entropy-budget claim is stated by `pr_gibbs_slow_budget`, `pr_gibbs_slow_budget_part1` and `pr_gibbs_slow_budget_part2`: eventually, for every β in [0, B], the relative entropy of the initial law with respect to the Gibbs reference law is at most $N b_N$.
    - In these three budget declarations, B and the sequence $b_N$ are fixed before the initial laws are chosen. The form in which the laws are chosen before B is not a separate declaration; it follows from the `pr_gibbs_slow` declarations applied to $b_N/2$ by a one-line argument, as in the manuscript's proof.
    - The Gibbs clause also asserts that the partition function is positive and finite and that both relative entropies are finite, which is stronger.
    - **Effect:** the conjunction of the eight declarations covers the proposition.

#### Supplied arguments and replaced citations (P)

None of these changes a statement.

1. **Appendix A: perturbed exponents.**
   - The exponent table is computed at a base point and then said to be perturbed, but the perturbed values are not written out.
   - The Lean proof states the perturbed conditions and proves them by explicit strict-margin estimates: each perturbed form is at most its base value plus an explicit perturbation, with explicit thresholds (`KineticRiesz/Exponents/Perturb.lean`).

2. **`cor:cov`: a borderline case.**
   - Under `eq:range`, the case in which the only available q has 2q = d has no written convergence argument up to the maximal time.
   - The Lean proof reselects q′ = d/2 − 1. Then the extra condition holds trivially and the existing route applies.

3. **Proof of `thm:tagged`: the pair estimate without the score.**
   - The proof uses a variant of `lem:pair` for independent characteristics, without the score. This variant is not an instance of `lem:pair`, and the text only sketches it.
   - The Lean development proves it separately.

4. **`th:round`: odd particle numbers.**
   - The proof does not treat odd N. In Lean the product law is used at the odd sizes and also at finitely many small sizes.
   - A helper declaration, `th_round_oddN_patch`, shows that at every size the product law has the first-marginal and zero-relative-entropy properties (for its marginals and for itself) needed for `eq:init`, zero observed entropy, symmetry, a density, and smoothness of that density for smooth $f_0$.
   - `eq:energy` for the product law comes from the i.i.d. energy argument of P5. Measurability of the time-one map comes from a general fact about laws with densities, and the probability-density property is proved separately; neither comes from the helper.
   - The even-size gap clause is not claimed for the product law.

5. **`eq:energy` for i.i.d. data.**
   - The manuscript proves this for product data in Section 4 (subsection `sec:correct`). The interaction term is handled by truncating the kernel: a variance bound for the truncated pair sum, plus the truncation remainder. The kinetic term follows from the $L^1$ law of large numbers.
   - The text later uses the step for product data without proof or cross-reference:
     - in Section 5, in the product branch of `th:failure` for particle numbers not divisible by $m$, and for $Q_N^+$ in the proof of `cor:cov` and `th:contrast`;
     - in Section 6, in the product branches of the proof of `th:slow`.
   - At the Section 5 uses, the Lean proof applies the manuscript's own argument, proved once as `KineticRiesz.Impl.LaneG.Failure.tendsto_energy_prodLaw` (file `KineticRiesz/LaneG/FailureEnergy.lean`). The odd-size product branch of `th:round` (P4) uses the same declaration. So do the product branches of `th:slow`, through `KineticRiesz.Impl.LaneH.SlowUltra.product_energyCond`. The truncation is needed because the kernel need not be square-integrable.

6. **Section 5: the failure construction.**
   - One construction, parametrized by the symmetry and the cap law, is proved once and instantiated twice. This covers the plane-exchange variant for every even $d \ge 4$ with $2q = d$ outside `eq:range`, which the text justifies by "estimates unchanged".

7. **Appendix B: local existence, uniqueness and continuation in the weighted class, and `cor:weak`.** These steps are written out in Lean:
   - the continuation argument for `cor:weak`, as a uniform step glued finitely often (`KineticRiesz.Impl.LaneA.WeakEnvelope.controlled_continuation`, `KineticRiesz/Impl/LaneA/WeakFinish.lean`);
   - uniqueness across the whole weighted class, not just for the iterates (`KineticRiesz.LaneA.weightedCharSol_eqOn`, `KineticRiesz/Impl/LaneA/WeightedCharSolEqOn.lean`);
   - the almost-everywhere bound for the initial Hessian on the zero set, via the vanishing of the gradient there (a standard fact the text uses without proof).

8. **Section 5: short bridges.** These one-line steps are proved in full in Lean:
   - that the smooth solution belongs to the main theorem's class with a horizon beyond time one (`KineticRiesz/Pro/CovPositive.lean`, `smooth_open_end` and `weighted_lifespan`);
   - the triple case of a motion bound (`KineticRiesz/LaneG/FailureWithinTriple.lean`, `ae_triple_within_endpoint`);
   - the union bound for repeated groups (`KineticRiesz/Impl/LaneG/FailEntLabelCount.lean`, `card_repeated_mul_le`). The Lean bound has $k^2$ in place of the binomial coefficient, with the same limit.

9. **A cited compensated-integrability inequality.**
   - The manuscript cites this inequality without proof (Serre, arXiv:1803.02641, Theorem 2.2).
   - It is proved in Lean. The proof keeps the duality structure of the cited argument: it tests the row divergence against smooth compactly supported vector fields with bounded components and uses the arithmetic–geometric mean inequality for determinants. It does not use the optimal-transport (Brenier/Monge–Ampère) step of the cited proof. Instead it uses a finite construction: a packing of disjoint ellipsoids on which the matrix field is bounded below, and a Laguerre-cell (power-diagram) potential for finitely many slopes, smoothed by a soft maximum. General integrable fields follow by mollification and Fatou's lemma.
   - The statement proved is `serreIC1Stmt`, proved as `KineticRiesz.Pro.IC.serre`; it is at least what the manuscript uses, up to the constant.
   - Some cases of `th:contrast` and `pr:continuum` depend on it. So do part 1 of `th:slow`, the main `th:slow` declaration through part 1, and the corresponding slow and budget declarations of `pr:gibbs`, in the cases d = 4 with 3/2 < s ≤ 2 and d = 5 with s = 2. The import closure of the part-2 declarations of `th:slow` and `pr:gibbs` also reaches the proof; whether they depend on it at the level of constants has not been established.

10. **A cited partition-function bound.**
    - The manuscript cites a bound on the logarithm of the modulated partition function.
    - It is replaced by self-contained arguments:
      - for `cor:contig`, which needs a bounded logarithm: a positive-definite smoothed part plus a singular remainder removed by Gram elimination (for s < d/2);
      - for `pr:gibbs`, which needs only an o(N) bound: the manuscript's own truncated-kernel argument, which the manuscript applies for d/2 ≤ s < d, extended to 0 < s < d, with positive definiteness proved by a Gaussian semigroup identity instead of the Fourier transform; the case s = 0 of the failure part uses the `cor:contig` partition argument.
    - The parts of `pr:gibbs` for `th:slow` and the entropy budget, where 0 < s, use the same o(N) argument. Their Gibbs clause is proved through `KineticRiesz.LaneH.eqGibbs_of_entropy`, which applies `KineticRiesz.LaneH.log_partitionFn_div_tendsto`.

11. **Short bridges in the `th:slow` and `lem:gavg` arguments.** The text treats these steps as immediate or uses them without proof. None of them is a hypothesis of a Lean statement:
    - that the perturbed initial datum $g^0$ belongs to the main theorem's class with a horizon $h \lt T_*$: `compact_smooth_to_weighted` and `ofReal_le_tstar_of_compact_weighted` (`KineticRiesz/Impl/LaneH/SlowUltra/`), with `compact_extend_fwd` for the strict inequality, assembled in `compact_strong_product_of_l233` (`KineticRiesz/Impl/LaneH/SlowUltra/CompactStrong.lean`);
    - the time-reversal and symmetry steps: `perturbed_reverse` (`KineticRiesz/Impl/LaneH/RemStab/WinRev.lean`) and `endFlow_reverse`, with symmetry lemmas such as `bind_isSymmetric` and `exactEndpoint_symmetric` (`KineticRiesz/Impl/LaneH/SlowUltra/`);
    - that the density $f^\circ$ is a Schwartz function: `fCirc_positive_schwartz`, with `positiveRadial_raw_schwartz` (`KineticRiesz/Impl/LaneH/SlowUltra/`);
    - short-time existence for the strictly positive Schwartz density $f^\circ$: the Schwartz branch of `lem_local`, with uniqueness from `unique_of_schwartz_sol` (`KineticRiesz/Impl/LaneH/SlowUltra/PositiveTime.lean`);
    - conservation of energy for the limit solution, used in the `th:slow` argument: `energy_conservation_all_s` (`KineticRiesz/Impl/LaneH/SlowUltra/ContinuumEnergyAll.lean`), through a cutoff limit.

    The declarations for the first, second and fourth steps were identified from names, docstrings and call sites; their use inside `th_slow` was not traced at the level of constants.

12. **`lem:packet`: steps asserted in the text.** These are proved in Lean, and none is a hypothesis of `lem_packet`:
    - the existence of the propagator for the linearized packet equation, which the text assumes. It is built by a causal Neumann series, with uniqueness from a Volterra argument;
    - a uniform bound on the position support of the packet, by a first-exit argument;
    - a uniform comparison of characteristics on the early time interval;
    - the inverse-function step for the rescaled derivative of the characteristic map, and the reconstruction of a tensor by a linear left inverse.

    Declarations: the propagator in `KineticRiesz/Pro/PropSeries.lean` and `PropVolterra.lean`; the early-interval comparison in `KineticRiesz/Pro/BootEarly.lean`; the first-exit argument in `KineticRiesz/Pro/BootClosure.lean` (the declaration for the position-support bound itself was not pinned); the inverse-function step in `KineticRiesz/Impl/LaneO/Packet/GlobalInverseSmooth.lean`; the tensor reconstruction in `KineticRiesz/Pro/TopTensor.lean`.

## How the formal proofs differ from the manuscript's proofs

Apart from the supplied arguments P1–P12, which an independent reviewer has checked against the source and the Lean files, the Lean proofs were not compared with the manuscript's proofs argument by argument.

About one hundred internal route changes were recorded during development. None of them changes a numbered statement or a frozen declaration. Some changed the interfaces of internal helper lemmas. It is not claimed that every route change used by a shipped proof received an independent verdict; only the supplied arguments P1–P12 were reviewed against the source. Representative examples:

- **Measure preservation of characteristic flows:** by a Lie–Trotter splitting, instead of Liouville's theorem.
- **Uniqueness in the weighted class:** a Lagrangian gap estimate with Picard iteration, instead of the weighted sup-norm inequality.
- **Uniqueness for $s \le d - 2$:** the manuscript's Osgood argument, but with the density bound taken from the solution class and an explicit comparison function.
- **Moment bounds (`lem:mom`):** a Khintchine inequality with a different constant.
- **`eq:easy` implies `eq:length`:** a Vitali covering in place of dyadic grids.
- **The grid construction of `lem:powers`:** a base-$2m$ digit expansion with an extra absorber box.
- **`pr:many`:** trimming, gauge coordinates, an energy band and a residual product, instead of the printed random-Fourier construction.
- **`cor:equal`:** a horizon restriction in the `th:class` branch plus a trimming and residual branch.
- **`cor:global` in the logarithmic two-dimensional case:** a dyadic cascade argument.
- **`cor:weak`, identification of weak solutions (Appendix B):** an elementary dual substitute for optimal transport, with capped logarithmic costs, instead of Kantorovich–Rubinstein duality and a narrow limit of minimizing transport plans.
- **`cor:cov`:** a total-covariance computation, instead of a total-variance argument.
- **`lem:packet`, a vanishing step:** a reflection exchanging the first two coordinates, instead of a rotation by $\pi/2$. Any linear isometry that reverses the sign of the relevant bilinear form works.
- **`lem:packet`, a truncation estimate:** one integration by parts on all of space against a capped, Lipschitz potential, so there is no boundary term on a sphere.
- **`lem:packet`, the bootstrap:** the exponent is δ = s/2, with m = 8 derivatives. The text states δ < min(s, 1)/2. That the estimates need only 0 < δ < s has not been fully verified for s ≥ 1.
- **`lem:packet`, regularity of the characteristics:** a finite-order chain rule, applied to the second-order equation for the characteristics instead of the equivalent integral equation.
- **`th:slow`, a drift estimate:** a cruder bound using |v| ≤ 1 + |v|², with the same limit over small time windows.
- **`th:slow`, the energy of a mixture:** the exact energy bound for product laws, used as a dominating function over the mixing parameter, instead of truncation and the four-label argument.

Not documented here: how the proof of `lem:fieldder` discharges its near-endpoint exponent choices. The helpers `fieldder_open_d3`, `fieldder_open_d4` and `fieldder_open_d5` in `KineticRiesz/Exponents/Perturb.lean` are not used by any shipped proof.

## Outside the scope

- The remark on the 1/N normalization of `thm:fluct` and `thm:tagged`.
- Remarks (numbered in the manuscript, but not among the 30 formalized statements).
- Numerical checks that come with the manuscript.
- Propagation of chaos for i.i.d. data in the three-dimensional Coulomb case. The manuscript does not claim it either.

## Pinned sources used only as references

- **Duerinckx and Jabin, arXiv:2608.04104v3, Definition B.1:** the multi-time weak-duality extension used in the duality clause of `thm:fluct`.
- **Bresch, Duerinckx and Jabin, arXiv:2402.04695v3, Appendix A, Definition A.1:** weak duality solutions, needed by the definition above.

The definitions are transcribed from these sources and nothing is proved about the sources themselves. The fidelity of the transcription was not independently checked.
