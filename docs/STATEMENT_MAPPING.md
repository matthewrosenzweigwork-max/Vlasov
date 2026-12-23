# Statement mapping

This file maps each of the manuscript's 30 numbered statements to its Lean declarations. Statements are identified by their LaTeX labels.

**The mapping is about statements only.** For each row, a reviewer who did not write the Lean statement compared it with the manuscript statement, as given in the checked TeX source (see [SOURCE-VERSION.md](SOURCE-VERSION.md)). The comparison covered hypotheses, quantifier order, conclusions and every definition used. Nobody checked that the Lean proofs follow the manuscript's proofs; they often take different routes (see [ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md)).

The summaries below are informal descriptions written for this file. They are not the manuscript's statements. The Lean declaration is the authoritative formal statement.

## Verdicts

- **MATCH:** the Lean statement says what the manuscript statement says.
- **MATCH-WITH-NOTE:** the Lean statement is faithful, but the note records an equivalent reformulation, an encoding convention, a reading of ambiguous text, or a strengthening, or a recorded narrowing listed below. A strengthening means the Lean statement implies the manuscript statement.

Relative to the readings recorded in the notes and in ERRATA-AND-DEVIATIONS.md, no row weakens a main theorem. Nine recorded points are listed, with file and line, at the top of ERRATA-AND-DEVIATIONS.md. Eight are narrower than a literal reading of the printed text (for `lem:local`, than a recorded alternative reading):
- `lem:fieldder` admits the position-shift case only in the third distance range; like `prop:gradient`, it is also stated for the standing range $3 \le d \le 5$ of that part of Section 2, which is not a narrowing;
- the constants of `lem:fieldder` and `prop:gradient` are chosen after the cutoff radius and the parameters $h_0$, $\delta$ and $\kappa$;
- the `lem:stats` constant is chosen after the dimension;
- `pr:many` assumes $0 \lt T$;
- `cor:contig` covers times $t \ge 0$;
- `lem:perturb` holds for all sufficiently large $N$, with an existential neighbourhood for triples on the line;
- `lem:est` holds for all sufficiently large $N$;
- the `lem:local` continuation criterion reads "divergence" as unboundedness, so the stronger reading "tends to infinity" is not claimed.

The ninth is conditional rather than narrower: the `lem:gavg` declaration `lem_gavg_v3` takes the conclusions of `lem:packet` other than the variance clauses as hypotheses. Those hypotheses are discharged in the shipped unconditional literal forms of `lem:gavg`.

No other row was found to weaken the manuscript statement, add a hypothesis the manuscript does not have, or change the order of quantifiers in a way not recorded.

All 30 rows were compared. Of these, 1 is MATCH and 29 are MATCH-WITH-NOTE.

## Inclusion in this release

| Status | Rows |
|---|---|
| included | 30 |
| partial | 0 |
| excluded | 0 |

Every declaration of every row is in this release, 59 in all.

## Rows

### Theorem 1.1 · `th:contrast`

- **Summary (informal, not the statement):** In dimensions 3 and 4 with Coulomb-type interaction, one smooth initial density admits two correlated symmetric initial laws, one propagating chaos and one not, whose mixture keeps a nonzero covariance at time one.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneG.th_contrast`](../KineticRiesz/Frozen/LaneG/ThContrast.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Adds conclusion-side strengthenings: almost-sure unique collision-free survival, measurability of the time-one particle map, and existence and uniqueness of the smooth solution and flow. Limsup and liminf bounds are written in an equivalent epsilon/eventually form. The i.i.d. three-dimensional Coulomb question is not claimed.

### Theorem 1.2 · `thm:main`

- **Summary (informal, not the statement):** Propagation of chaos for kinetic systems with Riesz-type singular forces and weighted admissible data, before the existence time of the limit, for initial laws contiguous to the product law.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.thm_main`](../KineticRiesz/Frozen/LaneC/ThmMain.lean), [`KineticRiesz.thm_main_easy_implies_length`](../KineticRiesz/Frozen/LaneC/ThmMainEasyImpliesLength.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Split into the main theorem and a helper showing that the simpler sufficient condition implies the length condition; together they cover the in-particular clause. Uniqueness of the solution and flow on the time interval, and a measurability conjunct, are added as conclusions. Total variation is the unhalved distance, which does not affect limits equal to zero.

### Corollary 1.3 · `cor:global`

- **Summary (informal, not the statement):** For Riesz forces of either sign in the listed dimension and exponent ranges, the limit solution is global and the main theorem's conclusions hold on every time interval.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.cor_global`](../KineticRiesz/Frozen/LaneA/CorGlobal.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** The force is c times the Riesz force with c nonzero. The conclusions are the main theorem's conclusions verbatim; its strengthenings are inherited.

### Corollary 1.4 · `cor:weak`

- **Summary (informal, not the statement):** A weak-strong uniqueness statement: a distributional probability solution with suitable spatial integrability coincides with the smooth solution, and the main conclusions hold with it.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.cor_weak`](../KineticRiesz/Frozen/LaneA/CorWeak.lean), [`KineticRiesz.cor_weak_L2`](../KineticRiesz/Frozen/LaneA/CorWeakL2.lean), [`KineticRiesz.cor_weak_conclusions`](../KineticRiesz/Frozen/LaneA/CorWeakConclusions.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Three declarations whose conjunction is the corollary. There is no T > 0 premise for the identification; the conclusions declaration is guarded by 0 < T, as in thm:main, so T = 0 is not asserted (S2). Equality with the smooth solution is stated existentially rather than by quantifying over a solution class.

### Theorem 1.5 · `th:main`

- **Summary (informal, not the statement):** For rotation-admissible initial data satisfying the orbit conditions, construction of symmetric N-particle initial laws for which path convergence, fixed-label laws and tracking hold before the maximal time, with transfer of regularity.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneF.th_main`](../KineticRiesz/Frozen/LaneF/ThMain.lean), [`KineticRiesz.LaneF.extra_iff_poly`](../KineticRiesz/Frozen/LaneF/ExtraIffPoly.lean), [`KineticRiesz.LaneF.extra_of_lt_two_div`](../KineticRiesz/Frozen/LaneF/ExtraOfLtTwoDiv.lean), [`KineticRiesz.LaneF.extra_four_iff`](../KineticRiesz/Frozen/LaneF/ExtraFourIff.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** A single initial sequence carries all clauses jointly, which is a strengthening of the source's 'may be chosen'. Three auxiliary declarations check algebraic reformulations of the extra condition.

### Theorem 1.6 · `th:failure`

- **Summary (informal, not the statement):** Correlated, compactly supported initial data satisfying the energy condition for which chaos fails at time one, with the rate of the relative entropy and two-sided bounds in the logarithmic case.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneG.th_failure`](../KineticRiesz/Frozen/LaneG/ThFailure.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** All clauses share one set of witnesses. Survival and measurability conjuncts are added. The limsup bound is written in an equivalent epsilon form.

### Corollary 1.7 · `cor:cov`

- **Summary (informal, not the statement):** Extends the contrast theorem to further Riesz exponents, with two refinements: product initial data in the propagation range, and convergence up to the maximal time in the orbit case.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneG.cor_cov`](../KineticRiesz/Frozen/LaneG/CorCov.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** The two refinements bind their own witnesses, following separate source sentences. The standing condition s < d - 1 is not a premise; each case implies it.

### Theorem 1.8 · `th:slow`

- **Summary (informal, not the statement):** Failure of chaos at time one for initial laws whose relative entropy grows slower than any prescribed superlinear rate.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneH.th_slow`](../KineticRiesz/Frozen/LaneH/ThSlow.lean), [`KineticRiesz.LaneH.th_slow_part1`](../KineticRiesz/Frozen/LaneH/ThSlowPart1.lean), [`KineticRiesz.LaneH.th_slow_part2`](../KineticRiesz/Frozen/LaneH/ThSlowPart2.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Split into the main statement and the two cases of "More precisely". Part 1 assumes the range of eq:range, or d ≥ 3 with s in the range of eq:life; part 2 assumes the negation of that condition, the manuscript's "remaining cases". The two premises are complementary, so together they cover every case. Part 2's conclusion is the manuscript's disjunction; "product law" is read as the N-fold product of f0.

### Lemma 2.1 · `lem:mom`

- **Summary (informal, not the statement):** Moment and tail bounds for U-statistics of independent, not necessarily identically distributed variables with centered kernels.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.lem_mom`](../KineticRiesz/Frozen/LemMom/LemMom.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Uniformity of the constants is stated explicitly. The 'absolute' constant is chosen once per universe level.

### Lemma 2.2 · `lem:stats`

- **Summary (informal, not the statement):** L2, moment, tail and triple-sum bounds for degenerate U-statistics.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.lem_stats`](../KineticRiesz/Frozen/LaneB/LemStats.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Stated for an arbitrary probability law (a strengthening). A nonnegativity premise on a bound is a typing artifact of the encoding, implied by the source's norm bound. The constant the source calls absolute is chosen after the dimension, so it may depend on d; under the literal reading this is narrower (C14 in the errata-and-deviations record).

### Proposition 2.3 · `prop:criterion`

- **Summary (informal, not the statement):** A criterion: approximants with controlled logarithmic gradients imply collision-free dynamics with high probability, path convergence, contiguity and total-variation convergence of marginals.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.prop_criterion`](../KineticRiesz/Frozen/LaneB/PropCriterion.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** The criterion's index m ranges over positive integers and Lipschitz regularity is required only on the time interval; both weaken the hypothesis and so strengthen the result. Measurability conjuncts are added.

### Lemma 2.5 · `lem:pair`

- **Summary (informal, not the statement):** Estimates for the two-particle process with cutoffs, in several distance ranges.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneC.Sec2.lem_pair`](../KineticRiesz/Frozen/LaneC/Sec2/LemPair.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Constants are chosen before the cutoff parameters, matching the source convention. Existence and uniqueness of the pair path, and almost-everywhere differentiability, are added as conclusions. Exponent-table definitions were audited against the source tables.

### Lemma 2.6 · `lem:fieldder`

- **Summary (informal, not the statement):** A bound on expected field-derivative interaction terms in the second and third distance ranges.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneC.Sec2.lem_fieldder_v2`](../KineticRiesz/Frozen/LaneC/Sec2/LemFieldderV2.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** The position-shift case is allowed only in the third range, following the source's use. The conclusion is unconditional where the source works on a good event, so it is stronger. The constant may depend on the cutoff radius and on the parameters h0, delta and kappa (C14). The lemma is stated for 3 <= d <= 5, the standing range of Section 2 in which the displacements are used.

### Proposition 2.7 · `prop:gradient`

- **Summary (informal, not the statement):** Bounds on gradient terms in the second and third distance ranges, with stability under deletion of labels.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneC.Sec2.prop_gradient`](../KineticRiesz/Frozen/LaneC/Sec2/PropGradient.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** A bounded deterministic matrix is taken with operator norm at most one, which is equivalent by linearity. Constants are chosen after the cutoff radius. Stated for 3 <= d <= 5, the standing range of Section 2.

### Corollary 2.8 · `cor:contig`

- **Summary (informal, not the statement):** Modulated Gibbs initial laws are mutually contiguous with the product law, and chaos at any fixed time holds under one if and only if it holds under the other.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.cor_contig`](../KineticRiesz/Frozen/LaneC/CorContig.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** 'Any fixed t' is encoded as t >= 0, which is narrower than the literal text; negative times follow by velocity reversal, an argument that is not formalized (S12). The chaos predicate omits the symmetry requirement, which does not change the equivalence because both families are symmetric. A measurability conjunct is added.

### Theorem 3.1 · `thm:fluct`

- **Summary (informal, not the statement):** Convergence of the fluctuation field in a negative Sobolev space to the linearized evolution of the initial fluctuation, Gaussian for i.i.d. data, with a duality extension.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.thm_fluct`](../KineticRiesz/Frozen/LaneE/ThmFluct.lean), [`KineticRiesz.linBackward_existsUnique`](../KineticRiesz/Frozen/LaneE/LinBackwardExistsUnique.lean), [`KineticRiesz.kernel_locallyIntegrable`](../KineticRiesz/Frozen/LaneE/KernelLocallyIntegrable.lean), [`KineticRiesz.exists_isRadialCutoff`](../KineticRiesz/Frozen/LaneE/ExistsIsRadialCutoff.lean), [`KineticRiesz.exists_isPhaseCutoff`](../KineticRiesz/Frozen/LaneE/ExistsIsPhaseCutoff.lean), [`KineticRiesz.exists_isTestFamily`](../KineticRiesz/Frozen/LaneE/ExistsIsTestFamily.lean), [`KineticRiesz.prodLaw_isProbabilityMeasure`](../KineticRiesz/Frozen/LaneE/ProdLawIsProbabilityMeasure.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Uses the 1/(N-1) normalization of the numbered statement; the remark on the 1/N normalization lies outside it and is not formalized. The duality clause uses definitions transcribed from two cited preprints. The six supporting declarations are existence, integrability and well-definedness facts used by this row and the next.

### Theorem 3.3 · `thm:tagged`

- **Summary (informal, not the statement):** Joint central limit theorem for tagged-particle deviations and the fluctuation field for i.i.d. data, with a conditionally Gaussian structure.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.thm_tagged`](../KineticRiesz/Frozen/LaneE/ThmTagged.lean), [`KineticRiesz.Fluct.standardBorel_tagSpace`](../KineticRiesz/Frozen/LaneE/StandardBorelTagSpace.lean), [`KineticRiesz.Fluct.borelSpace_tagSpace`](../KineticRiesz/Frozen/LaneE/BorelSpaceTagSpace.lean), [`KineticRiesz.Fluct.secondCountable_tagSpace`](../KineticRiesz/Frozen/LaneE/SecondCountableTagSpace.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** The admissible truncation class is broader than 'by convolution', which is a strengthening. The scale parameter is 2^(-n) for natural n; only the limit of small scales matters, so this is equivalent to the source's dyadic scales below the cutoff radius. Fixed radii of the phase cutoff use the Euclidean norm. Three type-class facts about the tag space are separate declarations. See the note on non-vacuity below.

### Theorem 4.1 · `th:class`

- **Summary (informal, not the statement):** For the deformed-array class of initial data, path convergence under a likelihood condition or sub-logarithmic relative entropy, and total-variation results when q = 0.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneF.th_class`](../KineticRiesz/Frozen/LaneF/ThClass.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Grids and exponents are existentially quantified before the data, as the source fixes them once and for all; their cardinality is forced, so the witness cannot trivialize. There is no T > 0 premise.

### Lemma 4.2 · `lem:powers`

- **Summary (informal, not the statement):** Existence of exponents and grid families with prescribed total cardinality and side lengths.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneF.lem_powers`](../KineticRiesz/Frozen/LaneF/LemPowers.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Equal angular spacing is built into the angle definition. A positivity conjunct on side lengths is a harmless addition.

### Lemma 4.3 · `lem:est`

- **Summary (informal, not the statement):** Averaging, sup-norm and same-pair estimates for interaction kernels along the grid construction.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneF.lem_est`](../KineticRiesz/Frozen/LaneF/LemEst.lean), [`KineticRiesz.LaneF.exists_smooth_step`](../KineticRiesz/Frozen/LaneF/ExistsSmoothStep.lean), [`KineticRiesz.LaneF.exists_dyadicPartition`](../KineticRiesz/Frozen/LaneF/ExistsDyadicPartition.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** The statement quantifies over every grid family satisfying the conclusions of lem:powers. Two existence declarations show that the step-function and dyadic-partition premises are satisfiable. The bounds are asserted for all sufficiently large N, where the printed lemma has no size restriction; under the literal reading this is narrower (S7). Conjuncts that exclude default values are added in conclusion position.

### Lemma 4.4 · `lem:restore`

- **Summary (informal, not the statement):** Prescribing the first marginal by mixing with a product law, with control of relative entropy and energy.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneF.lem_restore`](../KineticRiesz/Frozen/LaneF/LemRestore.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Entropy inequalities are stated in the extended nonnegative reals. Truncation 'at any fixed level' is stated for all real levels.

### Proposition 4.5 · `pr:many`

- **Summary (informal, not the statement):** A procedure producing representatives of admissible initial laws by deforming orbits and permuting labels, close in total variation to arbitrary admissible targets.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneF.pr_many`](../KineticRiesz/Frozen/LaneF/PrMany.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** The procedure is existentially quantified; 'uniformly in these choices' is rendered as 'for every admissible selection'. Total variation is unhalved. The statement assumes 0 < T, so the degenerate case T = 0 is not asserted (S7).

### Proposition 4.6 · `pr:continuum`

- **Summary (informal, not the statement):** Approximation of rotation-admissible initial data by bump data, with flows and convergence of densities up to the maximal time.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneF.pr_continuum`](../KineticRiesz/Frozen/LaneF/PrContinuum.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** The inequality between densities is read almost everywhere. eq:slabs is imposed on the invariant lower semicontinuous representative of f0 (S17). The approximating densities are jointly smooth and supported in a fixed compact set.

### Corollary 4.8 · `cor:equal`

- **Summary (informal, not the statement):** The conclusions of th:main and th:class along a specific sequence of particle numbers.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneF.cor_equal`](../KineticRiesz/Frozen/LaneF/CorEqual.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Both theorems are written out in full along the subsequence. Clauses specific to q = 0 are dropped, since q >= 1 here. Its th:main part carries one jointly chosen sequence for all clauses (S6).

### Lemma 5.1 · `lem:perturb`

- **Summary (informal, not the statement):** Perturbative motion and Lipschitz estimates for isolated orbits of pairs and triples.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneG.lem_perturb`](../KineticRiesz/Frozen/LaneG/LemPerturb.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** The coupling, the exponents, the radii and the other allowed-set parameters are universally quantified (strengthenings). Existence and uniqueness of the exact trajectory are added as conclusions. The bounds are asserted for all sufficiently large N, and for triples on the line the small neighbourhood of the reference triple is existential; under a literal 'every N' reading this is narrower (S10).

### Theorem 6.1 · `th:round`

- **Summary (informal, not the statement):** Failure of chaos at even sizes with relative entropy of order N log N, together with rounding estimates at prescribed scales.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneH.th_round`](../KineticRiesz/Frozen/LaneH/ThRound.lean), [`KineticRiesz.LaneH.th_round_oddN_patch`](../KineticRiesz/Frozen/LaneH/ThRoundOddNPatch.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** The statement takes its own witnesses and restates every property needed instead of reusing those of th:failure. Rounding uses a fixed sign at zero (a null set). 'Along the even sizes' scopes only the gap clause. A helper declaration shows that at every size the product law has the first-marginal and zero-relative-entropy properties (for its marginals and for itself) needed for eq:init, zero observed entropy, symmetry, a density, and smoothness of that density for smooth f0. eq:energy for the product law comes from the i.i.d. energy argument (P5 in the errata record); measurability of the time-one map comes from a general fact about laws with densities, and the probability-density property is proved separately. The even-size gap clause is not claimed for the product law.

### Lemma 6.2 · `lem:packet`

- **Summary (informal, not the statement):** Existence of a smooth, compactly supported wave packet with dispersive decay and anisotropic velocity limits.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneH.lem_packet`](../KineticRiesz/Frozen/LaneH/LemPacket.lean)
- **Statement comparison verdict:** MATCH
- **Note:** The only hypotheses are the standing ones, 2 ≤ d and 0 < s < d. All objects are asserted to exist at once, and the solution is defined for all real times.

### Lemma 6.3 · `lem:gavg`

- **Summary (informal, not the statement):** Averaging estimates for the packet construction, in nested limits.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneH.lem_gavg_v3`](../KineticRiesz/Frozen/LaneH/LemGavgV3.lean), [`KineticRiesz.LaneH.lem_gavg_literal_v3`](../KineticRiesz/Frozen/LaneH/LemGavgLiteralV3.lean), [`KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3`](../KineticRiesz/Frozen/LaneH/LemGavgLiteralOfForallV3.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** lem_gavg_v3 takes the conclusions of lem:packet other than the variance clauses as hypotheses. The two literal forms are unconditional: they assume only 2 ≤ d and 0 < s < d, and assert a packet with all the conclusions of lem:packet together with the averaging conclusions. Their statements are identical, and there is a single proof: lem_gavg_literal_v3 is proved from lem_gavg_literal_of_forall_v3, which obtains the packet from lem_packet and applies lem_gavg_v3.

### Proposition 6.5 · `pr:gibbs`

- **Summary (informal, not the statement):** The failure constructions can be taken with modulated Gibbs reference laws.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.LaneH.pr_gibbs_round`](../KineticRiesz/Frozen/LaneH/PrGibbsRound.lean), [`KineticRiesz.LaneH.pr_gibbs_failure`](../KineticRiesz/Frozen/LaneH/PrGibbsFailure.lean), [`KineticRiesz.LaneH.pr_gibbs_slow`](../KineticRiesz/Frozen/LaneH/PrGibbsSlow.lean), [`KineticRiesz.LaneH.pr_gibbs_slow_part1`](../KineticRiesz/Frozen/LaneH/PrGibbsSlowPart1.lean), [`KineticRiesz.LaneH.pr_gibbs_slow_part2`](../KineticRiesz/Frozen/LaneH/PrGibbsSlowPart2.lean), [`KineticRiesz.LaneH.pr_gibbs_slow_budget`](../KineticRiesz/Frozen/LaneH/PrGibbsSlowBudget.lean), [`KineticRiesz.LaneH.pr_gibbs_slow_budget_part1`](../KineticRiesz/Frozen/LaneH/PrGibbsSlowBudgetPart1.lean), [`KineticRiesz.LaneH.pr_gibbs_slow_budget_part2`](../KineticRiesz/Frozen/LaneH/PrGibbsSlowBudgetPart2.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Eight declarations: one each for th:round and th:failure, three for th:slow (main statement and its two parts) and three for the entropy-budget clause. In the budget declarations the order is: for every B and every sequence b_N, there is Q_N. The Q-before-B form is not a separate declaration; it follows from the slow declarations applied to b_N/2 by a one-line argument, as in the manuscript's proof.

### Lemma B.1 · `lem:local`

- **Summary (informal, not the statement):** Local well-posedness of the smooth Vlasov-Riesz equation, with compact support, small coupling, convergence to free transport and a continuation criterion.
- **Status:** Included.
- **Declarations in this release:** [`KineticRiesz.lem_local`](../KineticRiesz/Frozen/LaneA/LemLocal.lean)
- **Statement comparison verdict:** MATCH-WITH-NOTE
- **Note:** Time intervals are two-sided (stronger). d = 1 is allowed for s > 0, as in the source. 'Divergence' in the continuation criterion is read as unboundedness (limsup infinite); the stronger reading 'tends to infinity' is not claimed (S3).

## Note on `thm:tagged`

One clause quantifies over a radial cutoff, a phase cutoff, a smooth truncation family, and a test family. Four existence theorems, including [`KineticRiesz.exists_isSmoothTruncation`](../KineticRiesz/Frozen/LaneE/ExistsIsSmoothTruncation.lean), provide compatible witnesses. The [public probe](../audit/TaggedNonvacuity.lean) constructs them in the order required and applies the corresponding clause. The smooth-truncation witness is additional support for the tagged theorem, not a 31st paper result or a 60th historical Comparator entry.
