# Verification

The covered results are the eight declarations in the [README](../README.md). The exact types of those declarations and a separate check of the definitions and carriers can be rechecked using the scripts in [verification](../verification). The public import exercise verifies that `import TerminalFieldCoulomb` exposes both forms of all four results.

## Verification of the proof source

The pinned proof source underwent a clean project-only build of 625 targets with pinned dependency caches, independent comparison against the manuscript (8 statements and 26 definitions), exact-type checks, a transitive-axiom audit, and fresh Lean kernel replay of the entire end-to-end import closure. The final public tree adds only provenance comments to 14 vendored Lean files after the exact staged build; removing those comments recovers the checked Lean source byte for byte. The version of the proof source before public packaging also had 623 modules checked by batched replay. These completed checks are not claims about editorial correctness or a human referee's report.

The separately frozen Comparator input pair covered the same eight declarations. Sandboxed Lake Comparator accepted their statements, permitted-axiom list and proofs using the default Lean kernel plus paranoid leanchecker, Nanoda, con-leche and con-ron. Negative controls rejected a changed statement and a proof using `sorryAx`. A separate optional lean4lean 4.35 run could not read a Lean 4.34.1 prelude constant and is not counted. Comparator was run on the pinned export pair, not rerun after editorial packaging.

## Packaging boundary

The public release retains the proof declarations and vendored source, changes editorial comments, moves source-inline axiom-print commands out of ordinary modules, and gives the root module a public import. It excludes the manuscript, drafts, session records, private logs, and build artifacts. The [public verification probes](../verification) keep the source comparison and machine checking separate from this new public-facing prose.

