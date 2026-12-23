# What can be checked?

The [build instructions](../README.md) give the reader commands in order. Use a clean checkout with empty project build artifacts; obtaining Mathlib’s upstream cache does not build this development.

| Check | What it establishes | What it does not establish |
|---|---|---|
| `lake build` | The pinned sources elaborate and compile. | That the theorem types say what the paper means. |
| [Axiom audit](../audit/Axioms.lean) | Every listed declaration is present as a theorem; its transitive dependencies use only `propext`, `Classical.choice` and `Quot.sound`. A missing export, `sorryAx`, unexpected axiom or project axiom fails the audit. | Proof-checking by a second implementation of the kernel. |
| [Tagged-particle witness check](../audit/TaggedNonvacuity.lean) | The public smooth-truncation theorem has the provider’s exact type; the four witnesses jointly inhabit the actual clause of Theorem 3.3. | A new numbered theorem of the paper. |
| `lake env leanchecker KineticRiesz` | Lean’s stock kernel rechecks compiled declarations in modules named `KineticRiesz` or prefixed by `KineticRiesz.`. Use `-v` to list them. | A replay of Mathlib, independent-kernel verification, or comparison with the manuscript. |

The reader can also check the source manifest (`sha256sum -c MANIFEST.SHA256` from the original Lean release directory). This checks the original release bytes, not truth. The Palomar staging tree has a separate source manifest.

## December 21, 2026: revised Vlasov release (historical evidence)

The clean build passed using Lean 4.35.0 and the pinned dependencies. The named theorem audit, the supporting axiom audit and the joint tagged-particle witness check passed. Lean’s stock kernel then replayed all **3,521 project modules**, including the root. These checks cover the source manifest with SHA-256 `03c09e41817594b97b9b38178bbc46fad669f66acbbea162718fdb017026a80c`. They do not constitute a new Comparator run or a check of the paper’s prose.

## What the preceding release established

At [the original public revision](https://github.com/matthewrosenzweigwork-max/Vlasov/tree/57233eab43b29013a61c0868fc24ae1d958aa899/Mean-field%20limit/Kinetic-Riesz), the maintainers built a clean checkout against an offline snapshot of the pinned dependencies, audited the 59 declarations, and replayed 3,519 project modules. The axiom checks reported exactly the standard three, and the replay exited successfully. The truncation provider constructed by convolution was checked and replayed separately. Its type and the private reviewed type were syntactically identical as Lean expressions; both directions of kernel definitional equality passed. There was no additional axiom in this proof. These are results for the preceding layout, not fresh receipts for this one.

Separate private checks covered 59 Comparator entries and 30 final manuscript rows. For seven entries the comparison used re-frozen versions with kernel checks linking those types back to the shipped declarations. The public release does not include those independent challenges or a runner for them. The [correspondence](STATEMENT_MAPPING.md) and [deviations](ERRATA-AND-DEVIATIONS.md) report a separate review of the mathematics stated; neither that review nor a kernel replay verifies the written proofs line by line.

For a more detailed report, run `lake env lean audit/SupportingAxioms.lean`. It prints the axiom dependencies of the 1,291 distinct supporting declarations previously reported by 1,291 commands during compilation. This diagnostic is separate from the required audit.
