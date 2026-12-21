# Kinetic Riesz systems: propagation of chaos and its failure

A Lean 4 formalization of the 30 numbered results of

**Matthew Rosenzweig**, *On the propagation of chaos for kinetic Riesz systems*, Hexagon 2612.02022v1 (<https://hexagonmath.org/2612.02022v1>; `main.tex` sha256 `44fafb1c60f1201e5c81854a0fef68a8cf12cbf24791b792bcb5b4284a389700`).

The Lean statements were compared with the TeX source of this preprint. The exact file used for the comparison is recorded in [the source-version note](docs/SOURCE-VERSION.md). No PDF was compared, including the one in [`Manuscripts/Kinetic-Riesz/`](../../Manuscripts/Kinetic-Riesz/). No TeX source is part of this release.

## What is formalized

The manuscript has 30 numbered statements: 9 theorems, 11 lemmas, 5 propositions and 5 corollaries. Each was formalized as one or more Lean declarations, and each Lean statement was compared with the manuscript statement by a reviewer who did not write it.

This release contains all 30:

- **30 rows are included.** Every declaration of the row is in this release, with a complete proof.

In total the release ships 59 theorem declarations.

The results cover both convergence (propagation of chaos) and the separate failure results for correlated initial data. None of them settles propagation of chaos for i.i.d. initial data in the three-dimensional Coulomb case. The contrast theorem only asserts the existence of correlated data.

**The comparison with the manuscript is for statements.** Apart from the supplied arguments listed in the errata-and-deviations record, the Lean proofs were not checked to follow the manuscript's proofs argument by argument, and in many places they take a different route. See [Errata and deviations](#errata-and-deviations).

### Statements and declarations

Rows are identified by the manuscript's LaTeX labels; printed theorem numbers are not used. The per-row comparison verdicts and notes are in [docs/STATEMENT_MAPPING.md](docs/STATEMENT_MAPPING.md).

| Label | Kind | Status in this release | Lean declarations shipped |
|---|---|---|---|
| `th:contrast` | Theorem | included | `KineticRiesz.LaneG.th_contrast` |
| `thm:main` | Theorem | included | `KineticRiesz.thm_main`, `KineticRiesz.thm_main_easy_implies_length` |
| `cor:global` | Corollary | included | `KineticRiesz.cor_global` |
| `cor:weak` | Corollary | included | `KineticRiesz.cor_weak`, `KineticRiesz.cor_weak_L2`, `KineticRiesz.cor_weak_conclusions` |
| `th:main` | Theorem | included | `KineticRiesz.LaneF.th_main`, `KineticRiesz.LaneF.extra_iff_poly`, `KineticRiesz.LaneF.extra_of_lt_two_div`, `KineticRiesz.LaneF.extra_four_iff` |
| `th:failure` | Theorem | included | `KineticRiesz.LaneG.th_failure` |
| `cor:cov` | Corollary | included | `KineticRiesz.LaneG.cor_cov` |
| `th:slow` | Theorem | included | `KineticRiesz.LaneH.th_slow`, `KineticRiesz.LaneH.th_slow_part1`, `KineticRiesz.LaneH.th_slow_part2` |
| `lem:mom` | Lemma | included | `KineticRiesz.lem_mom` |
| `lem:stats` | Lemma | included | `KineticRiesz.lem_stats` |
| `prop:criterion` | Proposition | included | `KineticRiesz.prop_criterion` |
| `lem:pair` | Lemma | included | `KineticRiesz.LaneC.Sec2.lem_pair` |
| `lem:fieldder` | Lemma | included | `KineticRiesz.LaneC.Sec2.lem_fieldder_v2` |
| `prop:gradient` | Proposition | included | `KineticRiesz.LaneC.Sec2.prop_gradient` |
| `cor:contig` | Corollary | included | `KineticRiesz.cor_contig` |
| `thm:fluct` | Theorem | included | `KineticRiesz.thm_fluct`, `KineticRiesz.linBackward_existsUnique`, `KineticRiesz.kernel_locallyIntegrable`, `KineticRiesz.exists_isRadialCutoff`, `KineticRiesz.exists_isPhaseCutoff`, `KineticRiesz.exists_isTestFamily`, `KineticRiesz.prodLaw_isProbabilityMeasure` |
| `thm:tagged` | Theorem | included | `KineticRiesz.thm_tagged`, `KineticRiesz.Fluct.standardBorel_tagSpace`, `KineticRiesz.Fluct.borelSpace_tagSpace`, `KineticRiesz.Fluct.secondCountable_tagSpace` |
| `th:class` | Theorem | included | `KineticRiesz.LaneF.th_class` |
| `lem:powers` | Lemma | included | `KineticRiesz.LaneF.lem_powers` |
| `lem:est` | Lemma | included | `KineticRiesz.LaneF.lem_est`, `KineticRiesz.LaneF.exists_smooth_step`, `KineticRiesz.LaneF.exists_dyadicPartition` |
| `lem:restore` | Lemma | included | `KineticRiesz.LaneF.lem_restore` |
| `pr:many` | Proposition | included | `KineticRiesz.LaneF.pr_many` |
| `pr:continuum` | Proposition | included | `KineticRiesz.LaneF.pr_continuum` |
| `cor:equal` | Corollary | included | `KineticRiesz.LaneF.cor_equal` |
| `lem:perturb` | Lemma | included | `KineticRiesz.LaneG.lem_perturb` |
| `th:round` | Theorem | included | `KineticRiesz.LaneH.th_round`, `KineticRiesz.LaneH.th_round_oddN_patch` |
| `lem:packet` | Lemma | included | `KineticRiesz.LaneH.lem_packet` |
| `lem:gavg` | Lemma | included | `KineticRiesz.LaneH.lem_gavg_v3`, `KineticRiesz.LaneH.lem_gavg_literal_v3`, `KineticRiesz.LaneH.lem_gavg_literal_of_forall_v3` |
| `pr:gibbs` | Proposition | included | `KineticRiesz.LaneH.pr_gibbs_round`, `KineticRiesz.LaneH.pr_gibbs_failure`, `KineticRiesz.LaneH.pr_gibbs_slow`, `KineticRiesz.LaneH.pr_gibbs_slow_part1`, `KineticRiesz.LaneH.pr_gibbs_slow_part2`, `KineticRiesz.LaneH.pr_gibbs_slow_budget`, `KineticRiesz.LaneH.pr_gibbs_slow_budget_part1`, `KineticRiesz.LaneH.pr_gibbs_slow_budget_part2` |
| `lem:local` | Lemma | included | `KineticRiesz.lem_local` |

Rows with several declarations are covered by their conjunction. Some rows also have supporting declarations; for example, three algebraic reformulations for `th:main`, and existence lemmas showing that universally quantified premises are satisfiable. The names are those of the shipped source files.

### Three headline statements

The blocks below are quoted verbatim from the source files. Each is followed in its file by ` :=` and the proof. `thm_main` lives in `namespace KineticRiesz` under `variable {d : ℕ}`; the other two live in `namespace KineticRiesz.LaneG`. All three files use `set_option autoImplicit false`.

**`thm:main`**, propagation of chaos before the existence time of the limit:

<!-- source: KineticRiesz/Frozen/LaneC/ThmMain.lean -->
```lean
theorem thm_main (hd : 2 ≤ d) (K : Pos d → Pos d) (s : ℝ) (hs0 : 0 ≤ s)
    (hKreg : ContDiffOn ℝ 2 K {0}ᶜ) (CK : ℝ) (hK : KernelBounds s CK K) (hrange : EqRange d s)
    (w f₀ : Phase d → ℝ) (hw : IsAdmissibleWeight w) (hf₀ : IsLengthAdmissible w f₀)
    (T : ℝ) (hT0 : 0 < T) (hT : ENNReal.ofReal T < vlasovTStar K w f₀)
    (Q : (N : ℕ) → Measure (Config d N)) (hQ1 : ∀ N, IsProbabilityMeasure (Q N))
    (hQ : ContiguousTo Q (prodLaw f₀)) :
    ∃ f : ℝ → Phase d → ℝ, ∃ Φ : ℝ → Phase d → Phase d,
      IsWeightedCharSol K w f₀ T f Φ ∧
      (∀ f' Φ', IsWeightedCharSol K w f₀ T f' Φ' →
        ∀ t ∈ Set.Icc (0 : ℝ) T, f' t = f t ∧ Φ' t = Φ t) ∧
      ∀ κ : ℕ → ℝ, ((κ = fun N : ℕ => ((N : ℝ) - 1)⁻¹) ∨ (κ = fun N : ℕ => (N : ℝ)⁻¹)) →
        Tendsto (fun N => Q N {Z | ¬ SurvivesOn (pairField (κ N) K) T Z}) atTop (𝓝 0) ∧
        (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun N => Q N {Z | ε ≤ (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N,
            ⨆ t : Icc (0 : ℝ) T, edist (particlePath (pairField (κ N) K) T Z t i)
              (Φ t (Z i))}) atTop (𝓝 0)) ∧
        ((∀ N : ℕ, ∀ t : Icc (0 : ℝ) T,
            AEMeasurable (fun Z => particlePath (pairField (κ N) K) T Z t) (Q N)) ∧
          ∀ tN : ℕ → Icc (0 : ℝ) T,
          ContiguousTo (fun N => lawAt (pairField (κ N) K) T (Q N) (tN N))
            (fun N => prodLaw (f (tN N)) N)) ∧
        ((∀ N, IsSymmetric (Q N)) → ∀ k : ℕ → ℕ, (∀ N, 1 ≤ k N) →
          Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0) →
          ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ N in atTop, ∀ hk : k N ≤ N, ∀ t : Icc (0 : ℝ) T,
            etvDist (margLE (k N) hk (lawAt (pairField (κ N) K) T (Q N) t))
              (prodLaw (f t) (k N)) ≤ ε)
```

**`th:contrast`**, the contrast theorem in dimensions 3 and 4:

<!-- source: KineticRiesz/Frozen/LaneG/ThContrast.lean -->
```lean
theorem th_contrast (d : ℕ) (hd : d = 3 ∨ d = 4) :
    let s : ℝ := (d : ℝ) - 2
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Qp Qm : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Qp N) ∧ IsSymmetric (densLaw (Qp N))) ∧
      (∀ N, IsCcProbDensity (Qm N) ∧ IsSymmetric (densLaw (Qm N))) ∧
      InitCond f₀ (fun N => densLaw (Qp N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qp N)) ∧
      InitCond f₀ (fun N => densLaw (Qm N)) ∧ EnergyCond s f₀ (fun N => densLaw (Qm N)) ∧
      (∀ T : ℝ, 0 < T → ∀ N, ∀ᵐ Z ∂(densLaw (Qp N)), SurvivesUniquelyOn (odeField s 1) T Z) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Qm N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qp N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Qm N))) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (mixLaw (densLaw (Qp N)) (densLaw (Qm N)))) ∧
      -- (1)
      (∀ T : ℝ, 0 < T →
        ∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 T f ∧
          (∀ f', IsSmoothRieszSol s 1 f₀ 0 T f' → ∀ t ∈ Icc (0 : ℝ) T, f' t = f t) ∧
          ∃ Φ : ℝ → Phase d → Phase d, IsSmoothCharFlow s 1 f 0 T Φ ∧
            (∀ Φ', IsSmoothCharFlow s 1 f 0 T Φ' → ∀ t ∈ Icc (0 : ℝ) T, Φ' t = Φ t) ∧
            ∀ k : ℕ, 1 ≤ k → ∃ Ψ : Config d k → C(Icc (0 : ℝ) T, Config d k), Continuous Ψ ∧
              (∀ z (t : Icc (0 : ℝ) T) i, Ψ z t i = Φ t (z i)) ∧
              (∀ n : ℕ, AEMeasurable (fun Z => (firstK k n).comp (particlePathC (odeField s 1) T Z))
                  (densLaw (Qp (k + n)))) ∧
              ∀ F : C(Icc (0 : ℝ) T, Config d k) →ᵇ ℝ,
                Tendsto (fun n : ℕ => ∫ Z, F ((firstK k n).comp (particlePathC (odeField s 1) T Z))
                    ∂(densLaw (Qp (k + n))))
                  atTop (𝓝 (∫ z, F (Ψ z) ∂(prodLaw f₀ k)))) ∧
      -- (2)
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      Tendsto (fun n : ℕ => expectFirstAtOne s φ (densLaw (Qp (n + 1)))) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Qm (2 * n + 1 + 1))) ≤ 1 / 2 + ε) ∧
      -- (3)
      InitCond f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      EnergyCond s f₀ (fun N => mixLaw (densLaw (Qp N)) (densLaw (Qm N))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 / 16 - ε ≤ covFirstTwoAtOne s φ
          (mixLaw (densLaw (Qp (2 * n + 2))) (densLaw (Qm (2 * n + 2)))))
```

**`th:failure`**, failure of chaos for correlated initial data:

<!-- source: KineticRiesz/Frozen/LaneG/ThFailure.lean -->
```lean
theorem th_failure (d : ℕ) (s : ℝ) (hs : (0 < s ∧ s < d) ∨ (s = 0 ∧ 2 ≤ d)) :
    let m : ℕ := if 2 ≤ d then 2 else 3
    ∃ (f₀ : Phase d → ℝ) (φ : Pos d → ℝ) (Q : (N : ℕ) → Config d N → ℝ),
      (IsProbDensity f₀ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₀ ∧ HasCompactSupport f₀) ∧
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ N, IsCcProbDensity (Q N) ∧ IsSymmetric (densLaw (Q N))) ∧
      InitCond f₀ (fun N => densLaw (Q N)) ∧ EnergyCond s f₀ (fun N => densLaw (Q N)) ∧
      (∀ N, ∀ᵐ Z ∂(densLaw (Q N)), SurvivesUniquelyOn (odeField s 1) 1 Z) ∧
      (∀ N, AEMeasurable (fun Z : Config d N => particlePath (odeField s 1) 1 Z timeOne) (densLaw (Q N))) ∧
      (∃ f : ℝ → Phase d → ℝ, IsSmoothRieszSol s 1 f₀ 0 1 f ∧
        (∀ f', IsSmoothRieszSol s 1 f₀ 0 1 f' → ∀ t ∈ Icc (0 : ℝ) 1, f' t = f t) ∧
        ∫ x, φ x * spatialDensity (f 1) x = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        expectFirstAtOne s φ (densLaw (Q (m * (n + 1) - 1 + 1))) ≤ 1 / 2 + ε) ∧
      (∀ hd : 2 ≤ d, ∀ A : Pos d ≃ₗᵢ[ℝ] Pos d,
        A (EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1) =
            EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1 →
          ∀ x v, f₀ (A x, A v) = f₀ (x, v)) ∧
      (0 < s → Tendsto (fun n : ℕ =>
          InformationTheory.klDiv (densLaw (Q (m * n))) (prodLaw f₀ (m * n)) /
            ENNReal.ofReal (((m * n : ℕ) : ℝ) * Real.log ((m * n : ℕ) : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (((m : ℝ) - 1) / m * ((d : ℝ) / s - 1))))) ∧
      (s = 0 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * ((2 * n : ℕ) : ℝ) ^ 2) ≤
            InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ∧
          InformationTheory.klDiv (densLaw (Q (2 * n))) (prodLaw f₀ (2 * n)) ≤
            ENNReal.ofReal (C * ((2 * n : ℕ) : ℝ) ^ 2))
```

The definitions used in these statements (`IsProbDensity`, `InitCond`, `EnergyCond`, `particlePath`, `vlasovTStar` and the others) are in the project's definition files. Each one was audited against the manuscript. Read them together with the statements. The frozen statements and the definitions they use are in [`KineticRiesz/Frozen/`](KineticRiesz/Frozen/).

## Toolchain and dependencies

- Lean: `leanprover/lean4:v4.35.0` (from `lean-toolchain`).
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679` (input revision `v4.35.0`).
- Other dependencies, pinned by Mathlib in `lake-manifest.json`:

| Package | Revision |
|---|---|
| plausible | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| LeanSearchClient | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| importGraph | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| proofwidgets | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| aesop | `4a174c490d8707121c4a9290800489f105d85e07` |
| Qq | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| batteries | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| Cli | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

Do not run `lake update` if you want to reproduce the checked build. Mathlib and the packages above are upstream dependencies; their results are not part of this formalization.

## Building

Install [elan](https://github.com/leanprover/elan). It selects the toolchain from `lean-toolchain`. Then run:

```bash
lake exe cache get   # download prebuilt Mathlib artifacts
lake build           # build this project
```

In a private run on a fresh checkout of this exact tree, `lake build` exited with code 0. It built 3519 project modules, the root module `KineticRiesz` and 3518 library modules, with no errors and no `declaration uses 'sorry'` warning. The build log also contains 1,337 info-level messages and 1,756 warnings; none is an error. 1,291 of the info messages are the output of `#print axioms` commands left in library files. One, whose lines begin "Error in Linarith", comes from a Mathlib tactic and is informational. The warnings are linter, deprecation and "Try this" suggestions; none is a `sorry` warning. That run was made by the maintainers, not by a reader. Every file of its checkout matched `MANIFEST.SHA256`. It had no network access: instead of `lake exe cache get`, it used a local sealed snapshot of the Lake packages, whose checksum was the same before and after the run. The root module imports the module of each of the 59 shipped headline declarations.

## Checking the results

See [docs/VERIFICATION.md](docs/VERIFICATION.md) for details.

- **Axiom audit.** After `lake build`, run `lake env lean audit/Axioms.lean` from this directory. It prints the axioms of each of the 59 shipped headline declarations, and also walks every constant they use. For each declaration the expected output is exactly `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx` and no axiom declared in this project. In the same private run, the audit exited with code 0 and printed `depends on axioms: [propext, Classical.choice, Quot.sound]` for all 59 declarations. The walk found no `sorryAx`, and no axiom is declared in this project.
- **Kernel replay (`leanchecker`).** After `lake build`, run `lake env leanchecker KineticRiesz` from this directory. It re-checks the compiled declarations with Lean's own kernel; it is not a verifier with an independent implementation. The target `KineticRiesz` selects modules by name: the root module `KineticRiesz` and every module whose name begins with `KineticRiesz.`. In this release these are the root and its 3518 library modules, 3519 in all. Mathlib and the other dependencies are not in the replay list. In the same private run the replay exited with code 0, and its verbose listing (`-v`) named exactly these 3519 modules. Run it before compiling the supplementary file below: that module's name also begins with `KineticRiesz.`, so afterwards it is replayed too.
- **Non-vacuity check for `thm:tagged`.** After `lake build`, run these two commands from this directory. The first compiles the supplementary proof into the build directory; the second runs the probe. See [docs/VERIFICATION.md](docs/VERIFICATION.md) for what the probe checks. In the same private run both commands exited with code 0.

  ```bash
  lake env lean -R supplementary/nonvacuity -o .lake/build/lib/lean/KineticRiesz/Impl/LaneE/ExistsIsSmoothTruncation.olean -i .lake/build/lib/lean/KineticRiesz/Impl/LaneE/ExistsIsSmoothTruncation.ilean supplementary/nonvacuity/KineticRiesz/Impl/LaneE/ExistsIsSmoothTruncation.lean
  lake env lean -DElab.async=false supplementary/nonvacuity/NonvacuityProbe.lean
  ```

  The probe cannot compare the supplementary proof with the stored type of the draft placeholder declaration `KineticRiesz.exists_isSmoothTruncation`, because that placeholder is not shipped in this release. Instead, the probe restates that statement and proves the restatement with the supplementary proof. A reader of this release therefore cannot check by machine that the restatement matches the unshipped placeholder.

The shipped source contains no `sorry` and no `axiom` declaration. In the same private run, a scan of every Lean file found the words `sorry` and `axiom` only inside comments, never in code, and found no `admit` at all.

## Status and limitations

- **Forms of `lem:gavg`.** The declaration `lem_gavg_v3` takes the conclusions of `lem:packet` other than the variance clauses as hypotheses, so it is conditional on its own. The two literal forms `lem_gavg_literal_v3` and `lem_gavg_literal_of_forall_v3` are unconditional and are shipped too; they have the same statement and a single proof: `lem_gavg_literal_v3` is proved from `lem_gavg_literal_of_forall_v3`, whose proof obtains the packet from `lem_packet` and applies `lem_gavg_v3`.
- **No draft statements are shipped.** Statements that were written but not proved are not in this release. Nothing in it is a placeholder proof.
- **Stale comments in the Lean files.** These are comments only:
  - The statement files under `KineticRiesz/Frozen/` were frozen before they were proved. 58 of them still carry an old module comment beginning "FROZEN_UNPROVED (DRAFT_SORRY…)".
  - The module comment of `KineticRiesz/Ext/ICProof/Statement.lean` calls its statement a "proposal, not approved, not frozen". The statement is proved, as `KineticRiesz.Pro.IC.serre`.
  - The docstring of `vlasovTStar` names a declaration `vlasovTStar_spec`, which does not exist in this release.
  - A few other comments describe earlier states of the work.

  The files are shipped unchanged, so that their bytes match `MANIFEST.SHA256` and the checked statements; every shipped declaration has a complete proof, as the checks above show.
- **Non-vacuity of a universal clause in `thm:tagged`.** One conclusion of `thm:tagged` is quantified over cutoffs, truncation families and test families. The library contains existence lemmas for three of the four premises: `exists_isRadialCutoff`, `exists_isPhaseCutoff` and `exists_isTestFamily`.
  - The fourth, the existence of a smooth truncation family, is proved in a supplementary file under `supplementary/nonvacuity/`. That file is not part of the library build.
  - A probe in the same directory checks that the four premises are jointly satisfiable.
  - The library's own declaration of the same name has no proof in this release and is not shipped.
- **Axioms.** The shipped headline declarations depend only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. This is the result of the axiom audit in a private run on a fresh checkout of this exact tree.
- **Statement correspondence only.** See [docs/STATEMENT_MAPPING.md](docs/STATEMENT_MAPPING.md). Strengthened, reformulated or interpreted clauses are listed in [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md).

## Errata and deviations

The full record is [docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md).

| Source | Errata | Deviations |
|---|---|---|
| The manuscript | 0 | 45 |

**Independent review.** Every entry of the record was checked against the TeX file recorded in [the source-version note](docs/SOURCE-VERSION.md) and against the Lean declarations of this release, by reviewers who did not write the record; their corrections are applied and the corrected record was rechecked. The review compared statements and named declarations; it did not re-check Lean proofs or elaborate Lean code. Points that were not verified or not traced are stated as such in the record.

Headline items:

- **No erratum is asserted.** Where the printed argument leaves a step unwritten, the Lean proof supplies it. These steps are listed as deviations, not errata.
- **Narrower than the literal text.** A few statements are narrower than a literal reading of the printed text, none of them a main theorem: `pr:many` assumes $0 \lt T$; `cor:contig` covers times $t \ge 0$; the `lem:stats` constant may depend on the dimension; the `lem:fieldder` and `prop:gradient` constants may depend on the cutoff radius and on $h_0$, $\delta$ and $\kappa$; `lem:perturb` and `lem:est` hold for all sufficiently large $N$ (and `lem:perturb` uses an existential neighbourhood for triples on the line); `lem:fieldder` admits the position shift only in the third range; and the `lem:local` continuation criterion reads "divergence" as unboundedness, so the stronger reading "tends to infinity" is not claimed. Each is recorded, with its file and line, in the errata-and-deviations record.
- **Conventions.** Kernels are total functions; relative entropy and integral quantities take values in $[0,\infty]$; total variation is the unhalved distance. The particle path is zero after breakdown, which is the manuscript's own convention, and every law statement through it also asserts measurability.
- **Strengthenings.** Several statements add conclusions such as uniqueness of the limit solution, collision-free survival or measurability, or quantify more generally than the printed text, for example over all grid families satisfying `lem:powers`.
- **Proof route.** A compensated-integrability inequality that the manuscript cites without proof is proved in Lean. A cited partition-function bound is replaced by a self-contained argument. Many internal steps follow different routes from the printed proofs.

## Credits

- **Matthew Rosenzweig**: project lead and contributor. The formalization was carried out under his direction.
- **Manuscript.** The Hexagon record of 2612.02022v1 declares its text origin as primarily AI-generated, with the declared AI tool OpenAI ChatGPT Astra-6.3.
- **Lean formalization.** The Lean statements, proofs, repairs and checks were produced by AI systems under Matthew Rosenzweig's direction:
  - **Claude models (Anthropic) in Claude Code:** Claude Opus 5.5, Claude Sonnet 5.5 and Claude Haiku 5.5. These agents coordinated the work. They wrote and froze 53 of the 59 shipped headline statements. The other six (`cor_global`, the three `cor_weak` declarations, `cor_contig` and `pr_gibbs_failure`) were drafted by external sessions; the Claude agents reviewed them independently and froze them. Every frozen statement and frozen shared definition was approved by the coordinating Claude agent, under authority delegated by Matthew Rosenzweig. The agents also wrote most of the modules in the `KineticRiesz/Impl/Lane…` directories and in `KineticRiesz/LaneG/`, and ran the build and audit checks.
  - **External AI sessions (unverified tool).** These delivered:
    - most of the modules under `KineticRiesz/Pro/` and `KineticRiesz/Ext/`, including those for `thm:main`, `th:main`, `th:round`, `thm:fluct`, `thm:tagged`, `cor:cov`, `pr:many` and `cor:equal`, and the proof bodies of the frozen `lem:packet`, literal `lem:gavg`, `th:failure` and `prop:gradient` statements;
    - the proof of `th:class`: the provider `KineticRiesz/Impl/LaneF/ThClass.lean` and the proof body of the frozen statement file `KineticRiesz/Frozen/LaneF/ThClass.lean`;
    - the modules for `th:slow`, `pr:gibbs` and `pr:continuum`, under `KineticRiesz/Impl/LaneH/SlowUltra/`, `KineticRiesz/Impl/LaneH/GibbsUltra/` and `KineticRiesz/Impl/LaneF/ContinuumUltra/`, with related files in `KineticRiesz/Impl/LaneH/` and `KineticRiesz/Frozen/LaneH/`, and the draft of the failure-clause statement of `pr:gibbs` (`pr_gibbs_failure`);
    - the statements and proofs of `cor:global`, `cor:weak` and `cor:contig`, and the proof of `th:contrast`, with their supporting modules in `KineticRiesz/Impl/LaneA/`, `KineticRiesz/Impl/LaneC/` and `KineticRiesz/Impl/LaneG/`.
  - **Later changes by the Claude agents.** Many of the externally delivered modules were afterwards re-laid out into the `KineticRiesz/Ext/` tree, ported to Lean modules, stripped of heartbeat options, or repaired. None of these changes alters a frozen statement; each recorded repair was independently reviewed or hash-verified.
  - **Origin not fully recorded** for files of the in-house tree that carry no author record: `KineticRiesz/ODE/` (1 file), `KineticRiesz/Shared/` (3), `KineticRiesz/Support/` (4), and 68 of the 69 files in `KineticRiesz/Frozen/Shared/`. This summary does not assign their authorship; the frozen definitions among them were approved as described above.
- **Statement review.** Each Lean statement was compared with the manuscript by a Claude agent that had not written it.
- **Ported code.** See [THIRD-PARTY.md](THIRD-PARTY.md).

## License

The ported and adapted files listed in [THIRD-PARTY.md](THIRD-PARTY.md) keep their own notices. The Mathlib-derived file carries its Apache-2.0 header; the license text is in [`LICENSES/Apache-2.0.txt`](LICENSES/Apache-2.0.txt). No separate license is declared for the original Lean code. The checked TeX source is not part of this release.
