# Verification

**About the recorded results.** The results quoted in sections 1–4 come from a private run on a fresh checkout of this exact tree. That run was made by the maintainers, not by a reader. Every file of its checkout matched `MANIFEST.SHA256`. It had no network access: instead of `lake exe cache get`, it used a local sealed snapshot of the Lake packages, whose checksum was the same before and after the run. They show what the commands below produced on this tree; a reader who runs the commands produces their own results.

This page describes:
- the checks a reader can run on this release;
- the private checks behind the statement comparison, given as summary facts only.

## What a reader can check

### 1. Build

```bash
lake exe cache get
lake build
```

The build must finish without errors. In the private run, `lake build` exited with code 0. It built 3519 project modules, the root module `KineticRiesz` and 3518 library modules, with no errors and no `declaration uses 'sorry'` warning. The build log also contains 1,337 info-level messages and 1,756 warnings; none is an error. 1,291 of the info messages are the output of `#print axioms` commands left in library files. One, whose lines begin "Error in Linarith", comes from a Mathlib tactic and is informational. The warnings are linter, deprecation and "Try this" suggestions; none is a `sorry` warning. The root module imports the module of each of the 59 shipped headline declarations.

### 2. Axiom audit

Run this after `lake build`, from this directory (`Mean-field limit/Kinetic-Riesz/`):

```bash
lake env lean audit/Axioms.lean
```

It prints `#print axioms` for each of the 59 shipped headline declarations listed in [STATEMENT_MAPPING.md](STATEMENT_MAPPING.md). It also walks every constant reachable from each declaration. Finally, it lists the axioms present in the environment and checks that none is declared in this project. For each one, the expected output is exactly:

```text
'<declaration>' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The output must contain no `sorryAx` and no axiom declared in this project.

In the private run, the audit exited with code 0. It printed the line above for all 59 declarations, the walk found no `sorryAx`, and the environment contained no axiom declared in this project.

### 3. Kernel replay (`leanchecker`)

Run this after `lake build`, from this directory (`Mean-field limit/Kinetic-Riesz/`):

```bash
lake env leanchecker KineticRiesz
```

This step re-checks the compiled declarations with Lean's own kernel. It is not a verifier with an independent implementation. The target `KineticRiesz` selects modules by name: the root module `KineticRiesz` and every module whose name begins with `KineticRiesz.`. In this release these are the root and its 3518 library modules, 3519 in all. Mathlib and the other dependencies are not in the replay list. Add `-v` to list the replayed modules.

In the private run, the replay exited with code 0, and the verbose listing named exactly these 3519 modules. The supplementary module of section 3a was compiled afterwards and replayed separately, also with exit code 0.

Run this step before section 3a. The supplementary module's name also begins with `KineticRiesz.`, so once it has been compiled into the build directory it is replayed too.

### 3a. Non-vacuity of a clause of `thm:tagged`

Run these after `lake build`, from this directory (`Mean-field limit/Kinetic-Riesz/`):

```bash
lake env lean -R supplementary/nonvacuity -o .lake/build/lib/lean/KineticRiesz/Impl/LaneE/ExistsIsSmoothTruncation.olean -i .lake/build/lib/lean/KineticRiesz/Impl/LaneE/ExistsIsSmoothTruncation.ilean supplementary/nonvacuity/KineticRiesz/Impl/LaneE/ExistsIsSmoothTruncation.lean
lake env lean -DElab.async=false supplementary/nonvacuity/NonvacuityProbe.lean
```

The first command compiles `supplementary/nonvacuity/KineticRiesz/Impl/LaneE/ExistsIsSmoothTruncation.lean` into the build directory, where the probe can import it. The second runs `supplementary/nonvacuity/NonvacuityProbe.lean`. The probe checks two things:
- the supplementary proof uses only the three standard axioms;
- together with the library's three other existence lemmas, it inhabits the premises of the universally quantified clause of `thm:tagged`.

The supplementary file is not part of the library build.

The probe cannot compare the supplementary proof with the stored type of the draft placeholder declaration `KineticRiesz.exists_isSmoothTruncation`, because that placeholder is not shipped in this release. Instead, the probe restates that statement and proves the restatement with the supplementary proof. A reader of this release therefore cannot check by machine that the restatement matches the unshipped placeholder.

In the private run, both commands exited with code 0.

### 4. Source scans

- The shipped Lean source contains no `sorry`, no `admit` and no `axiom` declaration. In the private run, a scan of every Lean file found the words `sorry` and `axiom` only inside comments, never in code, and found no `admit` at all. A reader can repeat such a scan, but it must skip comments: for example, one docstring contains the phrase "sorry-free".
- No unproved draft statement is shipped.

### 5. Statement review

Read each headline statement together with the definitions it uses, and compare it with the manuscript using [STATEMENT_MAPPING.md](STATEMENT_MAPPING.md) and [ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md).

## What was checked privately (summary only)

These checks were run during development, on a larger private tree. **This release does not reproduce them, and their counts do not describe this release.**

- **Statement comparison.**
  - All 30 numbered statements were compared with the manuscript by reviewers who did not write them.
  - Result: 1 MATCH, 29 MATCH-WITH-NOTE, no discrepancy.
  - The comparison then had a second independent review.
- **Certification.** All 30 rows were certified on the private tree. This rested on:
  - a transitive axiom audit, giving the three standard axioms for every headline declaration;
  - an independent challenge comparison of compiled statements against the reviewed statements, which passed for every headline declaration.
    - For seven declarations, `th_failure`, `pr_gibbs_failure`, `lem_perturb`, `thm_tagged`, `lem_packet`, `lem_gavg_literal_v3` and `lem_gavg_literal_of_forall_v3`, that comparison was run on re-frozen variants of the files, not on the files shipped here. The variants differ from the shipped statements only in imports and in proofs of propositions inside the statement. Binders, hypotheses, quantifier order and conclusions are identical. Each variant was linked to the shipped declaration by a kernel-level check that the two statements agree: definitional equality, or an equivalence proved by reflexivity.
- **Non-vacuity check for `thm:tagged`.** The proof of the existence of smooth truncation families, now shipped as a supplementary file, was kernel-checked against the original reviewed statement using only the three standard axioms. The same check confirmed that it and the three library existence lemmas together inhabit the premises of the universally quantified clause of `thm:tagged`.

**What applies to this release** is only what the reader checks in sections 1–5 above. These cover:
- the 59 shipped headline declarations;
- with their proofs, all 30 rows.

In the private run of this exact tree, the axiom audit (section 2) gave exactly the three standard axioms for all 59 shipped headline declarations, and the kernel replay (section 3) exited with code 0.

## What is not verified here

- **Proof correspondence.** That the Lean proofs follow the manuscript's proofs. Only statements were compared, apart from the supplied arguments P1–P12 of the errata-and-deviations record, which were reviewed independently.
- **The errata and deviations record, beyond its review.** The record was independently reviewed entry by entry and rechecked after correction. That review compared statements and named declarations; it did not re-check Lean proofs or elaborate Lean code. The points the record states as not verified or not traced remain unverified.
